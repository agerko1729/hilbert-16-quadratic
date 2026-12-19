import KeelRidge261
import ReedOrdinary261

/-! Near an ordinary Hopf point all sufficiently
    small periodic radii are simple. A pressure
    limit must be strong, or at least order two. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Keel
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
theorem ordinary_frees (k:Peak v a) (hz:(decode v).α=0) (hs:Fade.score (decode v)≠0):
    ∀ᶠ z:Node in 𝓝 (0,v), Peak z.2 a → ¬Unit a z.2 z.1:=by
  obtain ⟨e,hw⟩:=Shoal.focus k hz
  obtain ⟨P,_⟩:=hw.cubic (sub_ne_zero.mp hs)
  rw [←e] at P
  obtain ⟨r,hr,hh⟩:=FourCycles.Confinement.Hopf.local_ordinary P (e.symm ▸ hw.zt) k.eval
  have hc:=((Jump.smooth k.q).prod k.smooth).continuousAt
  have hp:∀ᶠ z:Node in 𝓝 (0,v),z.1<r:=continuousAt_fst.eventually_lt_const hr
  filter_upwards [continuousAt_snd.eventually (hc.eventually hh),hp] with z hh hp hz h
  have hs:deriv (scalar a z.2) z.1=0:=(dr_eq (hz.at_hit h.1).differentiableAt).symm.trans h.2
  exact hh hz.eval z.1 ⟨h.1.ray.pos,hp⟩ (sub_eq_zero.mpr h.1.fix) hs

theorem lowers (k:Peak v a) (h:Unit a v x):Down a v x:=
  ⟨h.1,(dr_eq (k.at_hit h.1).differentiableAt).symm.trans_le h.2.le⟩

theorem border {ι:Type*} {l:Ultrafilter ι} {b:ι→Site} {e:ι→ℝ}
    (k:Peak v a) (hb:Tendsto b l (𝓝 v)) (hh:∀ᶠ i in (l:Filter ι),Peak (b i) a ∧ Unit a (b i) (e i)):
    ∃ x,Tendsto e l (𝓝 x) ∧ ((x=0 ∧ (decode v).α=0 ∧ Fade.score (decode v)=0) ∨ Unit a v x):=by
  obtain ⟨x,hx,ht⟩:=k.down_limit hb (hh.mono fun _ h=>lowers h.1 h.2)
  refine ⟨x,hx,?_⟩
  rcases ht with ⟨rfl,hz⟩|ht
  · left;refine ⟨rfl,hz,?_⟩
    by_contra hn
    obtain ⟨i,he,hp⟩:=(hh.and ((hx.prodMk_nhds hb).eventually (ordinary_frees k hz hn))).exists
    exact hp he.1 he.2
  right
  exact ⟨ht,tendsto_nhds_unique ((k.at_slope ht).continuousAt.tendsto.comp (hx.prodMk_nhds hb))
    (tendsto_const_nhds.congr' (hh.mono fun _ h=>h.2.2.symm))⟩
theorem Inner.strong (h:Inner a v x) (k:Peak v a) (he:0≤Fade.score (decode v)):0<(decode v).α:=by
  rcases k.well.bound.2.2.1.eq_or_lt with hh|hh
  swap;exact hh
  have hp:=Shoal.positive k hh.symm (Shoal.rises k hh.symm (lowers k h.1) he)
  obtain ⟨t,ht,hh⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 x from Ioo_mem_nhdsGT h.1.1.ray.pos).and hp).exists
  exact (hh.not_ge (h.2 _ ht.1 ht.2)).elim

theorem Roof.omen (h:Roof f u) (hv:v∈ridge f u) (k:Peak v a):
    ((decode v).α=0 ∧ Fade.score (decode v)=0) ∨ (0<(decode v).α ∧ ∃ x,Inner a v x):=by
  by_contra hn
  apply mem_closure_iff_frequently.mp hv
  apply Filter.mem_iff_ultrafilter.mpr
  intro p hl
  apply Ultrafilter.eventually_not.mpr
  intro hh
  have ht:∀ᶠ w in (p:Filter Site), ∃ r,Peak w a ∧ Inner a w r:=by
    filter_upwards [hh,(Shoal.environment k).filter_mono hl] with w hw ha
    have hk:=ha hw.2.active.le
    obtain ⟨x,hx⟩:=hw.2.inner h.toBlocked hk
    exact ⟨x,hk,hx⟩
  obtain ⟨r,hr⟩:=ht.choice
  have hi:=tendsto_id.mono_left hl
  obtain ⟨x,hx,hz|hz⟩:=border k hi (hr.mono fun _ h=>⟨h.1,h.2.1⟩)
  · exact hn (.inl hz.2)
  have he:Inner a v x:=by
    refine ⟨hz,fun y hy hxy=>?_⟩
    have ht:=disk_return hz.1.periodic hz.1.surrounds hz.1.zero (horiz _) hz.1.ray.pos hz.1.launch_mem _ ⟨hy,hxy.le⟩
    apply le_of_tendsto ((Shoal.ca k ht).tendsto.comp hi)
    filter_upwards [hr,hx.eventually (Ioi_mem_nhds hxy)] with w hw he using hw.2.2 y hy he
  exact hn (.inr ⟨he.strong k (h.limits hv).2,_,he⟩)

end Chambers.Sct.Jump.Shoal.Keel