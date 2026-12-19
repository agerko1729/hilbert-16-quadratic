import HingeDisk261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
open Wheel (Guard RegularRim inner rim)
open Wheel.Wash (peg circle recenter)
open FourCycles Confinement One.Stable
variable {K G:Set Plane}
structure Rim (f:Coeff) (m:Plane) (K:Set Plane):Prop where
  good:m∈(field f).good
  period:(field (recenter f m)).PeriodicOrbit K
  rule:Guard (recenter f m) K
theorem on_rim (hg:(field f).PeriodicOrbit G) (hs:Surrounds G m)
    (hm:m∈(field f).good) (hr:0<(jac f m).1.2):Rim f m (circle m G):=
  ⟨hm,shifted hg,guard hm hr hg hs⟩
namespace Rim
variable (h:Rim f m K)
include h
theorem end_eq (hx:0<x) (hy:0<y) (ha:peg x∈K) (hb:peg y∈K):x=y:=by
  apply (div_eq_one_iff_eq hy.ne').mp
  apply Wheel.rim_eq (edge_all h.rule h.period hb) _ (div_pos hx hy)
  rw [Wheel.Wash.peg_ratio hy.ne'];exact edge_all h.rule h.period ha
theorem line (hx:0<x) (hm:peg x∈closure (inner K)):0<((field f).eval (launch m x)).2:=by
  have he:=disk_spin h.rule h.period hm (by simpa [peg] using hx.ne')
  rw [Wheel.spin,Wheel.Wash.center_vel,←field_eval] at he
  have hh:x*((field f).eval (launch m x)).2>0:=by simpa [Affine.wedge,launch,peg] using he
  exact pos_of_mul_pos_right hh hx.le
theorem ray (hx:0<x) (hm:peg x∈closure (inner K)):HasRay (field f) m x:=by
  have he:field (recenter f m)=(field f).about m:=rfl
  have ht:FourCycles.Rotation.Turns (field (recenter f m)) (closure (inner K) \ {0}):=by
    intro p hp;rw [field_eval];exact (disk_spin h.rule h.period hp.1 hp.2).ne'
  have hv:(field (recenter f m)).Traps (closure (inner K)):=disk_trap h.rule h.period
  rw [he] at hv ht
  obtain ⟨⟨y,v⟩,⟨hy,hy',hw⟩,hh⟩:=puncture_hit h.rule.compact_inner hv h.good ht hm ⟨hx,rfl⟩
  change v=0 at hw
  subst v
  have hu:=FourCycles.Field.about_hit hh
  have hr:=rayReturn_eq hy' hu
  exact ⟨hx,hr.symm ▸ hy',(h.line hx hm).ne',by rw [hr];exact (h.line hy' hy).ne',by rw [hr];exact hu⟩
theorem all (hx:0<x) (hm:peg x∈K):∀y∈Ioc 0 x,HasRay (field f) m y:=by
  intro y hy
  apply h.ray hy.1
  rcases hy.2.eq_or_lt with rfl|hl
  · exact Guard.rim_closure (edge_all h.rule h.period hm)
  exact subset_closure (Wheel.Wash.before hx (edge_all h.rule h.period hm) hy.1.le hl)
end Rim
theorem pegs (x:ℝ):peg x∈circle m G ↔ launch m x∈G:=by
  change (∃y∈G,y-m=peg x) ↔ m+peg x∈G
  constructor
  · rintro ⟨y,hy,he⟩;rwa [←he,show m+(y-m)=y by abel]
  exact fun h=>⟨_,h,by abel⟩
theorem fixed (h:Rim f m (circle m G)) (hp:(field f).PeriodicOrbit G) (hx:0<x) (he:launch m x∈G):
    x∈Ascend.hits (field f) m:=by
  have hm:=(pegs _).mpr he
  have hr:=h.all hx hm x ⟨hx,le_rfl⟩
  exact ⟨hr,sub_eq_zero.mpr (h.end_eq hr.pos' hx ((pegs _).mpr (hr.hit.mem_orbit hp he)) hm)⟩

end Chambers.Hinge
