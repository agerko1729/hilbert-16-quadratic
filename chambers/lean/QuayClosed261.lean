import QuayHarbor261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Quay
open FourCycles Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
open Ascend.Basin.Vale (Pin echo)
variable {p:Params} {m:Plane} {x y s t l r L I J:ℝ} {a:Patch→Plane} {u v d:Patch} {f:Coeff}
open Sct.Jump (Site Node F decode D dr dr_eq Hit returns window)
open Sct.Jump.Shoal.Keel (Shelf Visits)
open Sct.Jump (B Knot)
open Sct.Jump.Wire.Flex (Panel)
variable {c:Knot v} {z:ℝ}
open Sct.Jump.Reed (lane begin analytic derivative)
open Sct.Jump (scalar)
open Sct.Jump.Reed (edge alpha value)
open FourCycles.Restoration Ascend.Motion
open ChamberSourceVariation (ray)
open Sct.Jump (g g₀ g_smooth view_eq ratio_eq cols)
open Sct.Jump (Guide Rising tune tune_zero)
open Sct.Jump.Shoal.Keel (line line_move linear speed rising descend)
open Rock.Beacon (pack input forceGap)
open ChamberResponse (yA)
open Sct.Jump.Wire (vector)
open Sct.Jump.Fade (score)
variable {q C A Z:ℝ}

theorem ordinary_frees (k:Peak v a) (hz:(decode v).α=0) (hs:Sct.Jump.Fade.score (decode v)≠0):
    ∀ᶠ z:Node in 𝓝 (0,v), Peak z.2 a → ¬Critical a z.2 z.1:=by
  obtain ⟨e,hw⟩:=k.focus hz
  obtain ⟨P,_⟩:=hw.cubic (sub_ne_zero.mp hs)
  rw [←e] at P
  obtain ⟨r,hr,hh⟩:=FourCycles.Confinement.Hopf.local_ordinary P (e.symm ▸ hw.zt) k.eval
  have hc:Tendsto (fun w:Site=>(Flow.coefficients (decode w).field,a w)) (𝓝 v) (𝓝 (Flow.coefficients (decode v).field,a v)):=
    (Chambers.Hopf.params.tendsto _).comp (k.works.prodMk k.smooth.continuousAt).tendsto
  have hp:∀ᶠ z:Node in 𝓝 (0,v),z.1<r:=continuousAt_fst.eventually_lt_const hr
  filter_upwards [continuousAt_snd.eventually (hc.eventually hh),hp] with z hh hp hz h
  have hs:deriv (scalar a z.2) z.1=0:=(dr_eq (hz.at_hit h.1).differentiableAt).symm.trans h.2
  exact hh hz.eval z.1 ⟨h.1.ray.pos,hp⟩ (sub_eq_zero.mpr h.1.fix) hs

theorem strong_inner (k:Peak v a) (h:Inner a v x):0<(decode v).α:=by
  rcases k.sound.alpha.eq_or_lt with hz|hz
  swap;exact hz
  obtain ⟨he,hw⟩:=k.focus hz.symm
  have hs:0≤Sct.Jump.Fade.score (decode v):=sub_nonneg.mpr ((le_div_iff₀ hw.beta).mpr (by rw [mul_comm];exact k.sound.cut))
  rcases hs.eq_or_lt with ht|hs
  · have heq:=sub_eq_zero.mp ht.symm
    let i:=h.1.1
    obtain ⟨G,hG,hr⟩:=i.ray.orbit i.zero i.fix
    have hu:launch (a v) x∈G∩markRay (a v):=hG.symm ▸ mem_singleton _
    have hh:G⊆upperHalfPlane:=by rw [hr.periodic.eq_of_mem i.periodic hu.1 i.launch_mem];exact i.upper
    have hp:=k.sound.toArea.range
    obtain ⟨L,_,d,hv⟩:=Saddle.flights_of_return hp hh hr
    have hd:deriv (rayReturn (decode v).field (a v)) x≤1:=(k.convert.mp h.1).one.le
    rw [hv,Real.exp_le_one_iff,sub_nonpos] at hd
    exact (hd.not_gt (Saddle.weak_equal_repels hp (by linarith [hw.lo]) hw.kp hz.symm hw.beta k.index.theta heq _)).elim
  have hp:∀ᶠ t in 𝓝[>] (0:ℝ),0<D a (t,v):=by
    obtain ⟨g,b,hb,hc,hg,_,ht⟩:=((hw.cubic (sub_ne_zero.mp hs.ne')).order_sign hw).2
    filter_upwards [eventually_mem_nhdsWithin,ht,(hc.eventually_const_lt (hg.symm ▸ mul_pos hb hs)).filter_mono nhdsWithin_le_nhds]
      with t ht hv hh
    change 0<rayReturn (decode v).field (a v) t-t
    rw [he,hv];exact mul_pos (pow_pos ht _) hh
  obtain ⟨t,ht,hh⟩:=Strong.later h.1.1.ray.pos hp
  exact (hh.not_ge (h.2 _ ht.1 ht.2)).elim

theorem Blocked.closed (hf:Blocked f) (hl:-(1/2)<v.1.1) (hq:v.1.1<0) (ht:0<(decode v).θ)
    (hh:v∈closure {w|Cargo f w}):Cargo f v:=by
  have hs:Settle f v:=mem_closure_iff_frequently.mp (closure_minimal
    (s:={w|Cargo f w}) (t:=closure {w|Label f w}) (fun _ h=>mem_closure_iff_frequently.mpr h.settle) isClosed_closure hh)
  by_contra hn
  apply mem_closure_iff_frequently.mp hh
  apply Filter.mem_iff_ultrafilter.mpr
  intro p hP
  apply Ultrafilter.eventually_not.mpr
  intro hh
  have hi:=tendsto_id.mono_left hP
  obtain ⟨a,k⟩:=persistence (index (p:=decode v) hl hq ht) hq hi hh
  have ht:∀ᶠ w in (p:Filter Site), ∃r,Peak w a ∧ Inner a w r:=by
    filter_upwards [hh,k.place.filter_mono hP] with w hw ha
    have hk:=ha hw.toInitial.toShore
    obtain ⟨x,hx⟩:=hw.owns hk
    exact ⟨x,hk,hx⟩
  obtain ⟨r,hr⟩:=ht.choice
  obtain ⟨x,hx,hz|hz⟩:=border k hi (hr.mono fun _ h=>⟨h.1,h.2.1⟩)
  · obtain ⟨rfl,hz⟩:=hz
    apply hf.stuck v
    refine ⟨hs,hz,⟨a,k⟩,.inl ?_⟩
    by_contra hn
    obtain ⟨i,he,hp⟩:=(hr.and ((hx.prodMk_nhds hi).eventually (ordinary_frees k hz hn))).exists
    exact hp he.1 he.2.1
  have he:Inner a v x:=by
    refine ⟨hz,fun y hy hxy=>?_⟩
    have ht:=disk_return hz.1.periodic hz.1.surrounds hz.1.zero (horiz _) hz.1.ray.pos hz.1.launch_mem _ ⟨hy,hxy.le⟩
    apply le_of_tendsto ((k.ca ht).tendsto.comp hi)
    filter_upwards [hr,hx.eventually (Ioi_mem_nhds hxy)] with w hw he using hw.2.2 y hy he
  exact hn ⟨fresh k (strong_inner k he) he.1,hs,a,x,k,he⟩
end Chambers.Quay
