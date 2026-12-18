import SctJumpSolo261

/-! All approaches by singleton fields have the
    same limiting radius. At this radius the
    limiting sign is strictly changing. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Jump
open FourCycles Confinement One.Stable
variable {a : Site→Plane} {v : Site} {x y : ℝ}
structure Pivot (a : Site→Plane) (v : Site) (x : ℝ) : Prop where
  frame : Frame v a
  hit : Hit a v x
  some : ∃ᶠ u : ℝ×Site in 𝓝 (x,v),Solo a u.2 u.1

theorem Frame.choose {f : Coeff} (h : Frame v a) (hc : Close f v) (ho : (field f).cycles.encard=1) :
    ∃ x,Pivot a v x:=by
  by_contra! hn
  apply hc
  apply Filter.mem_iff_ultrafilter.mpr
  intro l hl
  apply Ultrafilter.eventually_not.mpr
  intro hh
  obtain ⟨r,hr⟩:=((hh.and (h.stable.filter_mono hl)).mono fun _ h=>h.2.linked h.1 ho).choice
  have hi:=tendsto_id.mono_left hl
  obtain ⟨x,hx,hx'⟩:=h.compact hi (hr.mono fun _ h=>h.hit)
  exact hn x ⟨h,hx',(hx.prodMk_nhds hi).frequently hr.frequently⟩

namespace Pivot
variable (k : Pivot a v x)
include k
theorem zero : D a (x,v)=0:=sub_eq_zero.mpr k.hit.fix
theorem sign : 0≤dr a (x,v):=by
  by_contra! hn
  obtain ⟨_,h,h'⟩:=(k.some.and_eventually ((k.frame.at_slope k.hit).continuousAt.eventually_lt_const hn)).exists
  exact h'.not_gt h.pos
theorem lower (hy : 0<y) (hxy : y<x) : D a (y,v)≤0:=by
  by_contra! hn
  have hr:=disk_return k.hit.periodic k.hit.surrounds k.hit.zero (horiz _) k.hit.ray.pos k.hit.launch_mem y ⟨hy,hxy.le⟩
  have hc : ContinuousAt (fun u : ℝ×Site=>(y,u.2)) (x,v):=by fun_prop
  obtain ⟨_,hh,h₁,h₂⟩:=(k.some.and_eventually
    (((show ContinuousAt (Prod.fst : ℝ×Site→ℝ) (x,v) from continuousAt_fst).eventually_const_lt hxy).and (hc.eventually ((k.frame.at_ray hr).1.continuousAt.eventually_const_lt hn)))).exists
  exact h₂.not_gt (hh.left hy h₁)
theorem upper (hxy : x<y) (hr : returns a v y)
    (he : ∀ᶠ w : ℝ×Site in 𝓝 (x,v),window a w.2 w.1 y) : 0≤D a (y,v):=by
  by_contra! hn
  have hc : ContinuousAt (fun u : ℝ×Site=>(y,u.2)) (x,v):=by fun_prop
  obtain ⟨_,hh,h₁,h₂,h₃⟩:=(k.some.and_eventually (((show ContinuousAt (Prod.fst : ℝ×Site→ℝ) (x,v) from continuousAt_fst).eventually_lt_const hxy).and
    ((hc.eventually ((k.frame.at_ray hr).1.continuousAt.eventually_lt_const hn)).and he))).exists
  exact h₂.not_gt (hh.right h₁ h₃)
theorem beyond (hy : Hit a v y) : ∀ᶠ t in 𝓝 y,x<t → 0≤D a (t,v):=by
  have hc : ContinuousAt (fun u : ℝ×(ℝ×Site)=>((u.2.1,u.1),u.2.2)) (y,(x,v)):=by fun_prop
  obtain ⟨S,hS,T,hT,h⟩:=mem_nhds_prod_iff.mp (hc.eventually (k.frame.around k.hit hy))
  filter_upwards [hS] with t ht hh
  have he : ∀ᶠ w : ℝ×Site in 𝓝 (x,v),window a w.2 w.1 t:=
    Filter.mem_of_superset hT fun w hw=>h (show (t,w)∈S×ˢT from ⟨ht,hw⟩)
  exact k.upper hh (he.self_of_nhds _ ⟨hh.le,le_rfl⟩) he
theorem isolated : ∀ᶠ t in 𝓝[≠] x,D a (t,v)≠0 :=
  Ascend.isolated (k.frame.good k.hit) k.frame.tr_neg.ne k.hit.ray.pos
    (disk_return k.hit.periodic k.hit.surrounds k.hit.zero (horiz _) k.hit.ray.pos k.hit.launch_mem)
theorem left : ∀ᶠ t in 𝓝[<] x,D a (t,v)<0:=by
  filter_upwards [k.isolated.filter_mono (nhdsLT_le_nhdsNE _),Ioo_mem_nhdsLT k.hit.ray.pos] with t ht h
  exact (k.lower h.1 h.2).lt_of_ne ht
theorem right : ∀ᶠ t in 𝓝[>] x,0<D a (t,v):=by
  filter_upwards [k.isolated.filter_mono (nhdsGT_le_nhdsNE _),self_mem_nhdsWithin,
    (k.beyond k.hit).filter_mono nhdsWithin_le_nhds] with t ht h h'
  exact (h' h).lt_of_ne ht.symm
theorem unique (j : Pivot a v y): x=y:=by
  rcases lt_trichotomy x y with h|h|h
  · obtain ⟨t,ht,hp⟩:=((show ∀ᶠ t in 𝓝[>] x,t∈Ioo x y from Ioo_mem_nhdsGT h).and k.right).exists
    exact ((j.lower (k.hit.ray.pos.trans ht.1) ht.2).not_gt hp).elim
  · exact h
  obtain ⟨t,ht,hp⟩:=((show ∀ᶠ t in 𝓝[>] y,t∈Ioo y x from Ioo_mem_nhdsGT h).and j.right).exists
  exact ((k.lower (j.hit.ray.pos.trans ht.1) ht.2).not_gt hp).elim
theorem near {W : ℝ×Site→Prop} (h : ∀ᶠ w in 𝓝 (x,v),W w) :
    ∀ᶠ t in 𝓝 v,∀ y,Solo a t y → W (y,t):=by
  apply Filter.mem_iff_ultrafilter.mpr
  intro l hl
  by_contra! hn
  have hp : ∀ᶠ z in (l:Filter Site),∃ r,Solo a z r ∧ ¬W (r,z):=by
    filter_upwards [Ultrafilter.eventually_not.mpr hn] with z hz
    push Not at hz
    exact hz
  obtain ⟨r,hr⟩:=hp.choice
  have hi:=tendsto_id.mono_left hl
  obtain ⟨u,hu,hx⟩:=k.frame.compact hi (hr.mono fun _ h=>h.1.hit)
  have hk : x=u:=k.unique ⟨k.frame,hx,(hu.prodMk_nhds hi).frequently (hr.mono fun _ h=>h.1).frequently⟩
  rw [hk] at h
  obtain ⟨_,ha,hb⟩:=(hr.and ((hu.prodMk_nhds hi).eventually h)).exists
  exact ha.2 hb
theorem flat (hz : dr a (x,v)=0) : iteratedDeriv 2 (Confinement.delta (decode v).field (a v)) x=0:=by
  let f:=Confinement.delta (decode v).field (a v)
  have hd : deriv f x=0:=(dr_eq (k.frame.at_hit k.hit).differentiableAt).symm.trans hz
  have hc : ContinuousAt f x:=((k.hit.ray.regular k.hit.zero).1.sub analyticAt_id).continuousAt
  have he : f x=0:=k.zero
  suffices H : deriv (deriv f) x=0 by
    rw [iteratedDeriv_succ,iteratedDeriv_one];exact H
  rcases lt_trichotomy (deriv (deriv f) x) 0 with h|h|h
  · obtain ⟨t,ht,hu⟩:=(k.right.and ((isLocalMax_of_deriv_deriv_neg h hd hc).filter_mono nhdsWithin_le_nhds)).exists
    exact ((hu.trans_eq he).not_gt ht).elim
  · exact h
  obtain ⟨t,ht,hu⟩:=(k.left.and ((isLocalMin_of_deriv_deriv_pos h hd hc).filter_mono nhdsWithin_le_nhds)).exists
  exact ((he.symm.trans_le hu).not_gt ht).elim
end Pivot
end Chambers.Sct.Jump
