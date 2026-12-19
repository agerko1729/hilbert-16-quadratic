import CorkBerth261

/-! One-cycle fields in this chart have negative
    displacement below their unique fixed ray and
    positive displacement farther out as long as
    the return exists on the intervening interval. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open FourCycles Confinement One.Stable
variable {a : Site→Plane} {v : Site} {x y : ℝ}
structure Solo (a : Site→Plane) (v : Site) (x : ℝ) : Prop where
  frame : Frame v a
  reg : F v∈U
  hit : Hit a v x
  only : ∀ y,Hit a v y → y=x
theorem Frame.solo (h : Frame v a) (hu : F v∈U) (hc : (field (F v)).cycles.encard=1) :
    ∃ x,Solo a v x:=by
  obtain ⟨G,hG⟩:=Set.encard_eq_one.mp hc
  have hg : (field (F v)).PeriodicOrbit G:=(show G∈(field (F v)).cycles by rw [hG];simp).1
  have hs:=h.toPeak.surrounds G hg
  change (decode v).field.PeriodicOrbit G at hg
  obtain ⟨u,_,hx,he⟩:=launches hg hs
  refine ⟨u true,h,hu,⟨h.zero,h.height,disk_return hg hs h.zero (horiz _) hx (he true) _ ⟨hx,le_rfl⟩,
    periodic_fixed hg hs h.zero (horiz _) hx (he true)⟩,?_⟩
  intro z hz
  have hh : Set.range hz.L.z∈(field (F v)).cycles:=
    (Ascend.strong_orbit hz.periodic h.zero (horiz _) h.tr_neg.ne hz.surrounds).1
  rw [hG,mem_singleton_iff] at hh
  exact NestAnnulus.unique_hit hz.L (horiz _) h.zero hz.surrounds hz.ray.pos hx hz.launch_mem (hh.symm ▸ he true)
theorem Frame.linked {f : Coeff} (h : Frame v a) (hj : JoinedIn U f (F v)) (ho : (field f).cycles.encard=1) :
    ∃ x,Solo a v x:=h.solo hj.target_mem ((count hj).symm.trans ho)

namespace Solo
variable (h : Solo a v x)
include h
theorem zero : D a (x,v)=0:=sub_eq_zero.mpr h.hit.fix
theorem pos : 0<dr a (x,v):=by
  have hn : dr a (x,v)≠0:=fun e=>nonneutral h.reg (h.frame.tangent ⟨h.hit,e⟩)
  obtain ⟨L,R,hL,hla,hb,hl,_,ht⟩:=Ascend.sink_window h.hit h.frame.tr_neg h.hit.ray.pos le_rfl
  have hh : window a v L x:=fun _ hz=>ht _ ⟨hL.trans_le hz.1,hz.2.trans hb.le⟩
  obtain ⟨y,hy,he,hp⟩:=find_cross true (f:=Confinement.delta (decode v).field (a v)) hla
    (fun _ ht=>((hh _ ht).regular h.frame.zero).1.sub analyticAt_id) ⟨hl.le,h.zero.ge⟩
  have he:=h.only y ⟨h.frame.zero,h.frame.height,hh y hy,sub_eq_zero.mp he⟩
  subst y
  rw [dr_eq (h.frame.at_hit h.hit).differentiableAt] at hn ⊢
  exact lt_of_le_of_ne hp hn.symm

theorem left (hy : 0<y) (hy' : y<x) : D a (y,v)<0:=by
  obtain ⟨L,R,hL,hla,hb,hl,_,ht⟩:=Ascend.sink_window h.hit h.frame.tr_neg hy hy'.le
  have hh : window a v L y:=fun _ hz=>ht _ ⟨hL.trans_le hz.1,hz.2.trans (hy'.trans hb).le⟩
  by_contra! hn
  obtain ⟨u,hu,he,_⟩:=find_cross true (f:=Confinement.delta (decode v).field (a v)) hla
    (fun _ ht=>((hh _ ht).regular h.frame.zero).1.sub analyticAt_id) ⟨hl.le,hn⟩
  exact (hu.2.trans_lt hy').ne (h.only _ ⟨h.frame.zero,h.frame.height,hh _ hu,sub_eq_zero.mp he⟩)
theorem right (hy : x<y) (hr : window a v x y) : 0<D a (y,v):=by
  by_contra! hn
  obtain ⟨u,hu,he,hb⟩:=find_cross false (f:=Confinement.delta (decode v).field (a v)) hy
    (fun _ ht=>((hr _ ht).regular h.frame.zero).1.sub analyticAt_id) ⟨h.zero.ge,hn⟩
  have he:=h.only u ⟨h.frame.zero,h.frame.height,hr _ hu,sub_eq_zero.mp he⟩
  subst u
  change deriv (Confinement.delta (decode v).field (a v)) x≤0 at hb
  rw [←dr_eq (h.frame.at_hit h.hit).differentiableAt] at hb
  exact hb.not_gt h.pos
end Solo
end Chambers.Sct.Jump.Shoal