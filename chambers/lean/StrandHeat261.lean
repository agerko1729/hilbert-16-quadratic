import StrandOuter261

/-! Well chambers with two hyperbolic orbits
    must approach a loop from the side
    with negative saddle displacement. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Wire
open FourCycles
open ChamberTimeIntegral (Column)
open ChamberEndpointVariation (Family move)

open Strand (Fan)
variable {v:Site} {c:Knot v}
open Limit.AffineLocal
variable {u:Site} {f:Coeff} {a:Site→Plane} {m:Plane}
theorem excludes (h:Well (decode v)) (hm:Crest v m):∀ᶠ z:Site×Plane in 𝓝 (v,m),¬Stays (F z.1) roof z.2:=by
  apply Filter.mem_iff_ultrafilter.mpr
  intro l hl
  apply Ultrafilter.eventually_not.mpr
  intro hh
  have hx:Tendsto (Prod.snd:Site×Plane→Plane) l (𝓝 m):=continuousAt_snd.tendsto.mono_left hl
  have hv:= (works h.mode.2.2.1).tendsto.comp (continuousAt_fst.tendsto.mono_left hl)
  obtain ⟨x,he,hg⟩:=held closed_roof hv (Limit.well_upper h) (Limit.neg_well_upper h)
    (infinite_good h.mode) h.expands hh
  have he:=tendsto_nhds_unique he hx
  subst x
  rcases hg with ⟨_,hg⟩|⟨G,hg,hxG⟩
  · obtain ⟨n,_,_,_,hd,_,_,ht,_⟩:=Confinement.limiting_mark _ h.bound
    have hn:m≠n:=fun e=>(hd.trans_eq (Ascend.determinant ..)).not_gt (e ▸ hm.neg)
    exact ((ht _ (hm.pos h).le hn ((Ascend.evalu ..).trans hm.eval)).trans_eq (Ascend.trace ..)).ne' hg
  obtain ⟨z,hd,hu,⟨T,hT,hper⟩,rfl⟩:=hg
  obtain ⟨t,ht⟩:=hxG
  exact (show Loop (field (F v)) from ⟨z,hd,hu,T,hT,hper⟩).regular t (by
    change (field (F v)).eval (z t)=0
    rw [ht,Chambers.field_eval,hm.eval])

theorem Panel.withdraws (p:Panel v c):∀ᶠ w in 𝓝 v,Well (decode w) → ∀ a r,Outer a w r → p.gap w<0:=by
  have hm:=p.S.info.solve.self_of_nhds
  have hw:=p.S.info.well
  obtain ⟨u,hu,hu',hh⟩:=high_mem hm hw p.S.info.smooth.continuousAt (excludes hw hm)
  have hp:{x:Plane | u<x.2}∈𝓝 (p.S.a v):=continuousAt_snd.eventually_const_lt hu'
  filter_upwards [p.rails,hh,p.emits hp] with w hi hh ht hw a r ho
  rcases lt_trichotomy (p.gap w) 0 with he|he|he
  · exact he
  · exact (no_event ho.reg (.inr (.inr (.inr ((p.exact_event hi hw).mpr he))))).elim
  obtain ⟨G,hG,x,hx,hx'⟩:=ht he
  obtain ⟨z,hz,he⟩:=dominates ho hG hx
  have hz':u<z.2:=lt_of_lt_of_eq hx' he
  obtain ⟨y,hy⟩:=cap hw.mode ho.hit.periodic ⟨z,hz,hu.trans hz'⟩
  have h₀:=hh _ (hz'.trans_le (hy.bound _ hz)) (hy.below hw hi.1)
  rw [←hy.center] at h₀
  exact (h₀ (holds ho.downward hy.mem)).elim

theorem Panel.room_neg (p:Panel v c) (h:Bed f u) (hv:v∈shell f u):
    ∀ᶠ w in 𝓝 v,w∈room f u → p.gap w<0:=by
  obtain ⟨a,k⟩:=peak (h.well hv) (h.excess hv)
  filter_upwards [p.withdraws,k.place] with w hh ha hw
  have hu:=hw.2.2.2.target_mem
  obtain ⟨r,hr⟩:=(ha hw.2.2.1 hu).outer hu ((count hw.2.2.2).symm.trans h.two)
  exact hh (h.well (subset_closure hw)) a r hr
end Chambers.Sct.Jump.Wire
