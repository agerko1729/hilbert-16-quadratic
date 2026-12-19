import QuayPeak261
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
structure Solo (a : Site→Plane) (v : Site) (x : ℝ) : Prop where
  frame : Peak v a
  neg : (decode v).field.trace (a v)<0
  reg : F v∈U
  hit : Hit a v x
  only : ∀ y,Hit a v y → y=x
theorem Peak.solo (h : Peak v a) (ht : (decode v).field.trace (a v)<0) (hu : F v∈U) (hc : (field (F v)).cycles.encard=1) :
    ∃ x,Solo a v x:=by
  obtain ⟨G,hG⟩:=Set.encard_eq_one.mp hc
  have hg : (field (F v)).PeriodicOrbit G:=(show G∈(field (F v)).cycles by rw [hG];simp).1
  have hs:=h.room.surround hg
  change (decode v).field.PeriodicOrbit G at hg
  obtain ⟨u,_,hx,he⟩:=launches hg hs
  refine ⟨u true,h,ht,hu,⟨h.eval,h.height,disk_return hg hs h.eval (horiz _) hx (he true) _ ⟨hx,le_rfl⟩,
    periodic_fixed hg hs h.eval (horiz _) hx (he true)⟩,?_⟩
  intro z hz
  have hh : Set.range hz.L.z∈(field (F v)).cycles:=
    (Ascend.strong_orbit hz.periodic h.eval (horiz _) ht.ne hz.surrounds).1
  rw [hG,mem_singleton_iff] at hh
  exact NestAnnulus.unique_hit hz.L (horiz _) h.eval hz.surrounds hz.ray.pos hx hz.launch_mem (hh.symm ▸ he true)
theorem Peak.linked {f : Coeff} (h : Peak v a) (ht : (decode v).field.trace (a v)<0) (hj : JoinedIn U f (F v)) (ho : (field f).cycles.encard=1) :
    ∃ x,Solo a v x:=h.solo ht hj.target_mem ((Sct.Jump.count hj).symm.trans ho)

namespace Solo
variable (h : Solo a v x)
include h
theorem zero : D a (x,v)=0:=sub_eq_zero.mpr h.hit.fix
theorem pos : 0<dr a (x,v):=by
  have hn : dr a (x,v)≠0:=fun e=>nonneutral h.reg ((show Unit (decode v) (a v) x from ⟨h.hit,(dr_eq (h.frame.at_hit h.hit).differentiableAt).symm.trans e⟩).neutral)
  obtain ⟨L,R,hL,hla,hb,hl,_,ht⟩:=Ascend.sink_window h.hit h.neg h.hit.ray.pos le_rfl
  have hh : window a v L x:=fun _ hz=>ht _ ⟨hL.trans_le hz.1,hz.2.trans hb.le⟩
  obtain ⟨y,hy,he,hp⟩:=find_cross true (f:=Confinement.delta (decode v).field (a v)) hla
    (fun _ ht=>((hh _ ht).regular h.frame.eval).1.sub analyticAt_id) ⟨hl.le,h.zero.ge⟩
  have he:=h.only y ⟨h.frame.eval,h.frame.height,hh y hy,sub_eq_zero.mp he⟩
  subst y
  rw [dr_eq (h.frame.at_hit h.hit).differentiableAt] at hn ⊢
  exact lt_of_le_of_ne hp hn.symm

theorem left (hy : 0<y) (hy' : y<x) : D a (y,v)<0:=by
  obtain ⟨L,R,hL,hla,hb,hl,_,ht⟩:=Ascend.sink_window h.hit h.neg hy hy'.le
  have hh : window a v L y:=fun _ hz=>ht _ ⟨hL.trans_le hz.1,hz.2.trans (hy'.trans hb).le⟩
  by_contra! hn
  obtain ⟨u,hu,he,_⟩:=find_cross true (f:=Confinement.delta (decode v).field (a v)) hla
    (fun _ ht=>((hh _ ht).regular h.frame.eval).1.sub analyticAt_id) ⟨hl.le,hn⟩
  exact (hu.2.trans_lt hy').ne (h.only _ ⟨h.frame.eval,h.frame.height,hh _ hu,sub_eq_zero.mp he⟩)
theorem right (hy : x<y) (hr : window a v x y) : 0<D a (y,v):=by
  by_contra! hn
  obtain ⟨u,hu,he,hb⟩:=find_cross false (f:=Confinement.delta (decode v).field (a v)) hy
    (fun _ ht=>((hr _ ht).regular h.frame.eval).1.sub analyticAt_id) ⟨h.zero.ge,hn⟩
  have he:=h.only u ⟨h.frame.eval,h.frame.height,hr _ hu,sub_eq_zero.mp he⟩
  subst u
  change deriv (Confinement.delta (decode v).field (a v)) x≤0 at hb
  rw [←dr_eq (h.frame.at_hit h.hit).differentiableAt] at hb
  exact hb.not_gt h.pos
end Solo

end Chambers.Quay
