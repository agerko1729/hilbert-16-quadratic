import ShoalCatchSplit261

/-! Well chambers with two hyperbolic orbits
    must approach a loop from the side
    with negative saddle displacement. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
variable {p:Params}
variable {G:Set Plane} {x y:Plane} {r:ℝ}
theorem dominates (ho:Outer a v r) (hg:(decode v).field.PeriodicOrbit G) (hx:x∈G):
    ∃ z∈range ho.hit.L.z,x.2=z.2:=by
  obtain ⟨u,hu,hn,⟨T,hT,hper⟩,he⟩:=ho.hit.periodic
  let L:Loop (decode v).field:=⟨u,hu,hn,T,hT,hper⟩
  have h₀:range L.z=range ho.hit.L.z:=he
  have h₁:=ho.hit.launch_mem
  have hs:=ho.frame.toPeak.surrounds _ ho.hit.periodic
  rw [←h₀] at h₁ hs
  have ht:=horiz (decode v)
  have hz:=ho.frame.zero
  obtain ⟨k⟩:=NestAnnulus.radius L ht hz hs
  have hk:k.r=r:=NestAnnulus.unique_hit L ht hz hs k.pos ho.hit.ray.pos k.hit h₁
  have ha:=ho.frame.toPeak.surrounds _ hg
  have hper' := hg
  obtain ⟨u,hu,hn,⟨T,hT,hper⟩,rfl⟩:=hg
  let M:Loop (decode v).field:=⟨u,hu,hn,T,hT,hper⟩
  obtain ⟨j⟩:=NestAnnulus.radius M ht hz ha
  have hj:Hit a v j.r:=⟨hz,ho.frame.height,disk_return hper' ha hz ht j.pos j.hit _ ⟨j.pos,le_rfl⟩,
    periodic_fixed hper' ha hz ht j.pos j.hit⟩
  have hh:launch (a v) j.r∈Perko.Chart.frame.chords L:=(k.interval _ j.pos.le).mpr ((ho.last _ hj).trans_eq hk.symm)
  obtain ⟨s,hj⟩:=j.hit
  obtain ⟨t,rfl⟩:=hx
  change u s=launch (a v) j.r at hj
  have hf:u s∈Perko.Chart.frame.chords L:=hj.symm ▸ hh
  have hy:u t∈Perko.Chart.frame.chords L:=by
    rcases le_total s t with h|h
    · exact (Perko.Chart.frame.arc_chords_iff ht L (fun t _=>hu t) (right_mem_Icc.mpr h)).mpr hf
    exact (Perko.Chart.frame.arc_chords_iff ht L (fun t _=>hu t) (right_mem_Icc.mpr h)).mp hf
  obtain ⟨s,t,h₁,_,_,_⟩:=hy
  refine ⟨L.z s,h₀ ▸ mem_range_self _,?_⟩
  simpa only [Perko.Chart.height] using h₁.symm
open ChamberTimeIntegral (Column)
open ChamberEndpointVariation (Family move)

open Strand (Fan)
variable {v:Site} {c:Knot v}
open Limit.AffineLocal
variable {u:Site} {f:Coeff} {a:Site→Plane} {m:Plane}
theorem excludes (h:High (decode v)) (hm:North v m):∀ᶠ z:Site×Plane in 𝓝 (v,m),¬Stays (F z.1) roof z.2:=by
  apply Filter.mem_iff_ultrafilter.mpr
  intro l hl
  apply Ultrafilter.eventually_not.mpr
  intro hh
  have hx:Tendsto (Prod.snd:Site×Plane→Plane) l (𝓝 m):=continuousAt_snd.tendsto.mono_left hl
  have hv:= (works h.mode.2.2.1).tendsto.comp (continuousAt_fst.tendsto.mono_left hl)
  obtain ⟨x,he,hg⟩:=held closed_roof hv h.upper_roof h.neg_upper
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

theorem Board.withdraws (p:Board v c):∀ᶠ w in 𝓝 v,High (decode w) → ∀ a r,Outer a w r → p.gap w<0:=by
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
  have h₀:=hh _ (hz'.trans_le (hy.bound _ hz)) (cap_below hy hw hi.1)
  rw [←hy.center] at h₀
  exact (h₀ (holds ho.downward hy.mem)).elim

theorem Board.room_neg (p:Board v c) (h:Bed f u) (hv:v∈shell f u):
    ∀ᶠ w in 𝓝 v,w∈room f u → p.gap w<0:=by
  obtain ⟨a,k⟩:=peak (h.well hv) (h.excess hv)
  filter_upwards [p.withdraws,k.place] with w hh ha hw
  have hu:=hw.2.2.2.target_mem
  obtain ⟨r,hr⟩:=(ha hw.2.2.1 hu).outer hu ((count hw.2.2.2).symm.trans h.two)
  exact hh (h.well (subset_closure hw)) a r hr

end Chambers.Sct.Jump.Shoal
