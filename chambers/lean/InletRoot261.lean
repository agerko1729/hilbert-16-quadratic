import InletResponse261
import SctJumpDown261

/-! The first fixed launch after an outward displacement
    may be chosen to have nonexpanding multiplier. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Hit
open FourCycles.Confinement (disk_return periodic_fixed delta source_sign)
theorem launch0 (x:ℝ):FourCycles.launch 0 x=peg x:=by simp [FourCycles.launch,peg]
def Root (f:Coeff) (x:ℝ):=Ready (f,x)∧D (f,x)=0
def Down (f:Coeff) (x:ℝ):=Root f x ∧ deriv (FourCycles.Confinement.delta (field f) 0) x≤0
theorem Root.orbit (h:Root f x) (he:vel f 0=0):∃G,(field f).PeriodicOrbit G ∧ peg x∈G:=by
  obtain ⟨G,hG,hr⟩:=h.1.orbit ((field_eval _ _).trans he) (sub_eq_zero.mp h.2)
  exact ⟨G,hr.periodic,launch0 x ▸ (hG.symm.subset (mem_singleton _)).1⟩
theorem Root.radius (h:Root f x):0<x:=h.1.pos
theorem cut (he:vel f 0=0) (hxy:x<y) (hx:0≤D (f,x)) (hy:D (f,y)≤0)
    (hh:∀z∈Icc x y,Ready (f,z)):∃z,Down f z:=by
  obtain ⟨z,hz,he',hd⟩:=FourCycles.One.Stable.find_cross false (f:=FourCycles.Confinement.delta (field f) 0) hxy
    (fun z hz=>((regular (hh z hz) he).1.comp (analyticAt_const.prod analyticAt_id))) ⟨hx,hy⟩
  exact ⟨z,⟨hh z hz,he'⟩,hd⟩
variable {a:Sheet}
theorem periodic (ht:t^2≤4*a.Δ) (hx:0<x) (hp:(field (a.F t)).PeriodicOrbit G) (he:peg x∈G):
    Root (a.F t) x ∧ ∀y∈Ioc 0 x,Ready (a.F t,y):=by
  have hs:=(a.peg_polar ht hp he).1
  have hz:=(field_eval _ _).trans (a.mark t).1
  have hr:=disk_return hp hs hz (a.horiz t) hx ((launch0 x).symm ▸ he)
  exact ⟨⟨hr x ⟨hx,le_rfl⟩,sub_eq_zero.mpr (periodic_fixed hp hs hz (a.horiz t) hx ((launch0 x).symm ▸ he))⟩,hr⟩
theorem Root.shelf (h:Root (a.F t) x) (ht:t^2≤4*a.Δ):∀y∈Ioc 0 x,Ready (a.F t,y):=by
  obtain ⟨G,hG,hi⟩:=h.orbit (a.mark _).1
  exact (periodic ht h.radius hG hi).2
def Pushes (f:Coeff):=∀ᶠ x in 𝓝[>] (0:ℝ),Ready (f,x) → 0<D (f,x)
theorem strong (ht:0<t) (hw:t^2<4*a.Δ):Pushes (a.F t):=by
  have hg:(0:Plane)∈(field (a.F t)).good:=by
    refine ⟨(field_eval _ _).trans (a.mark _).1,?_⟩
    rwa [field_trace,field_det,(a.mark _).2.1,(a.mark _).2.2]
  exact (source_sign hg (by rwa [field_trace,(a.mark _).2.1])).filter_mono nhdsWithin_le_nhds
theorem Root.inside (h:Root (a.F t) x) (ht:t^2≤4*a.Δ) (hp:Pushes (a.F t)):
    ∃y∈Ioo 0 x,0<D (a.F t,y):=by
  obtain ⟨y,hy,hg⟩:=((show ∀ᶠ y in 𝓝[>] (0:ℝ),y∈Ioo 0 x from Ioo_mem_nhdsGT h.radius).and hp).exists
  exact ⟨y,hy,hg (h.shelf ht y ⟨hy.1,hy.2.le⟩)⟩
theorem Root.get_down (h:Root (a.F t) x) (ht:t^2≤4*a.Δ) (hp:Pushes (a.F t)):∃y,Down (a.F t) y:=by
  obtain ⟨y,hy,hg⟩:=h.inside ht hp
  exact cut (a.mark _).1 hy.2 hg.le h.2.le (fun z hz=>h.shelf ht z ⟨hy.1.trans_le hz.1,hz.2⟩)
theorem seen (h:a.Valid) (ht:t∈Ioo 0 a.cap):t∈h.route.seen ↔ ∃x,Down (a.F t) x:=by
  constructor
  · rintro ⟨x,G,hg⟩
    exact (periodic (h.narrow ht).le hg.positive hg.periodic hg.rim.1).1.get_down (h.narrow ht).le
      (strong ht.1 (h.narrow ht))
  rintro ⟨x,hx,_⟩
  obtain ⟨G,hG,hi⟩:=hx.orbit (a.mark _).1
  obtain ⟨y,hy⟩:=h.route.crossing ht hG (a.peg_polar (h.narrow ht).le hG hi).1
  exact ⟨y,G,hy⟩
end Hit
end Chambers.Sct.Inlet
