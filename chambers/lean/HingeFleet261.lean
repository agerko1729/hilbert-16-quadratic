import HingeTurn261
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
open Ascend (hits)
open Rock (D Switch)
open Ascend.Basin.Vale (passes passage)
variable {l a b u:ℝ}
open Ascend.Basin.Peak (tail tail_le)
structure Land (f:Coeff):Prop where
  low:leadingTag f= -2
  axis:Axis f
  hot:Hot f pole
theorem Land.room (h:Land f):Corners.Room f 0:=
  ⟨h.low,h.axis.zero,(good_det h.axis.1).trans_eq (field_det ..)⟩
theorem Land.direct (h:Land f):Direct f 0:=fun _ hv=>pos_of_mul_pos_right ((Wheel.Wash.focus h.axis.1).sign hv) h.axis.2.2.le
theorem Land.guide (h:Land f) (ht:0<tr f 0):Guide f 0:=⟨⟨h.low,ht,aligned_of h.direct,_,h.hot⟩,h.axis.1⟩
structure Low (f:Coeff) (x:ℝ) (G:Set Plane):Prop where
  hit:x∈hits (field f) 0
  down:deriv (gap f 0) x≤0
  orbit:(field f).PeriodicOrbit G
  peg:launch 0 x∈G
theorem low (he:vel f 0=0) (hx:x∈hits (field f) 0) (ht:deriv (gap f 0) x≤0):∃G,Low f x G:=by
  obtain ⟨G,hG,hr⟩:=hx.1.orbit ((field_eval ..).trans he) (sub_eq_zero.mp hx.2)
  exact ⟨G,hx,ht,hr.periodic,(hG.symm.subset (mem_singleton _)).1⟩
theorem Low.stay {K:Set Space} (h:Low f x G) (c:Land f) (hh:Lift.up '' G⊆K):
    Limit.AffineLocal.Stays f K (launch 0 x):=by
  have hm:=c.axis.1
  have hd:deriv (Confinement.delta (field f) 0) x≤0:=h.down
  rw [delta_eq h.hit.1 hm.1,sub_nonpos] at hd
  obtain ⟨I,hi,hr⟩:=h.hit.1.orbit hm.1 (sub_eq_zero.mp h.hit.2)
  have he:=hr.periodic.eq_of_mem h.orbit (hi.symm.subset (mem_singleton _)).1 h.peg
  subst I
  obtain ⟨w,T,hw,hK⟩:=Lift.of_periodic h.orbit
  obtain ⟨t,ht⟩:=hK.symm.subset (mem_image_of_mem Lift.up h.peg)
  refine ⟨fun s=>w (s+t),T,hw.shift t,by simpa using ht,fun s=>hh (hK.subset (mem_range_self (s+t))),?_⟩
  have heq:range (affine ∘ fun s=>w (s+t))=G:=by
    rw [←Wheel.lift_eq hK]
    ext p
    constructor
    · rintro ⟨s,rfl⟩;exact mem_range_self (s+t)
    rintro ⟨s,rfl⟩;exact ⟨s-t,by simp⟩
  rw [←Chambers.Return.multiplier (hw.shift t) (heq.symm ▸ hr)]
  exact hd

structure Fleet (f:Coeff) where
  v:ℕ→Coeff
  fields:Tendsto v tail (𝓝 f)
  x:ℕ→ℝ
  g:ℕ→Set Plane
  land:∀i,Land (v i)
  red:∀i,Low (v i) (x i) (g i)

namespace Fleet
variable (w:Fleet f)
def Hit (z:Plane):=∀U∈𝓝 z,∃ᶠi in (tail:Filter ℕ),∃a∈w.g i,a∈U
def Blocks (V:Set Plane):=∃K:Set Space,IsClosed K ∧ (∀ᶠi in (tail:Filter ℕ),Lift.up '' w.g i⊆K) ∧
    ∀a∈K,0<a.2→affine a∉V
theorem avoids {z:Plane} (h:¬w.Hit z):w.Blocks {z}:=by
  unfold Hit at h
  push Not at h
  obtain ⟨U,hU,hn⟩:=h
  refine ⟨closure (Lift.up '' Uᶜ),isClosed_closure,?_,?_⟩
  · filter_upwards [hn] with i hi
    rintro _ ⟨u,hu,rfl⟩
    exact subset_closure ⟨u,hi u hu,rfl⟩
  intro a ha hw hh
  rw [mem_singleton_iff] at hh
  have hj:∀ᶠ v in 𝓝 a,affine v∈U:=(Ridge.affine_cont hw).eventually (hh.symm ▸ hU)
  obtain ⟨v,⟨u,hu,rfl⟩,hv⟩:=((mem_closure_iff_frequently.mp ha).and_eventually hj).exists
  exact hu (Lift.affine_up u ▸ hv)
theorem separate {S:Set Plane} (hs:S.Finite) (h:∀z∈S,¬w.Hit z):w.Blocks S:=by
  induction S,hs using Set.Finite.induction_on with
  | empty => exact ⟨univ,isClosed_univ,.of_forall fun i=>subset_univ _,by simp⟩
  | @insert z S hz hs ih =>
    obtain ⟨J,hj,hf,hx⟩:=ih (fun v hv=>h v (mem_insert_of_mem _ hv))
    obtain ⟨K,hk,hg,hy⟩:=w.avoids (h z (mem_insert ..))
    refine ⟨J∩K,hj.inter hk,(hf.and hg).mono (fun _ h=>subset_inter h.1 h.2),?_⟩
    rintro a ⟨ha,hb⟩ hw (he|he)
    · exact hy _ hb hw he
    exact hx _ ha hw he

end Fleet

end Chambers.Hinge
