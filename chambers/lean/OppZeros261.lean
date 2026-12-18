import OppPolynomial261
open Set
noncomputable section
namespace Chambers.Opposite
open Chambers.Affine
open Chambers.Offset (form Raw)
open FourCycles (DoubleParams)
variable {p : DoubleParams} {y : ℝ}

theorem Test.eqmark (h : Test p) {z : Plane} (hz : vel (form p) z=0) :
    z.2 ≠ 0 ∧ z = mark p z.2 := by
  have ha := congrArg Prod.snd hz
  simp [vel,hom,form] at ha
  have hu : z.1*z.2=g p := by unfold g; linarith
  have hv : z.2 ≠ 0 := right_ne_zero_of_mul (hu.symm ▸ h.gpos.ne')
  exact ⟨hv,Prod.ext ((eq_div_iff hv).mpr hu) rfl⟩

structure Root (p : DoubleParams) (y : ℝ) : Prop extends Test p where
  lo : 1<y
  hi : y<11/10
  eqn : cubic p y=0

theorem Test.nonempty (h : Test p) : ∃ y, Root p y := by
  obtain ⟨y,hl,hu,he⟩ := h.root
  exact ⟨y,h,hl,hu,he⟩

theorem Test.base (h : Test p) : vel (form p) (mark p p.K) = 0 := by
  rw [value p h.shape.opp.1.ne,h.vanish]; rfl

theorem trace (h : Test p) (hy : y ≠ 0) :
    tr (form p) (mark p y) = -(y-1)*(y-p.K)/y := by
  have hh := h.shape.opp.2.2.2.2
  simp [tr,form,mark,g]
  field_simp; ring

namespace Root
variable (h : Root p y)
include h

theorem pos : 0<y := zero_lt_one.trans h.lo

theorem mark_eq : vel (form p) (mark p y)=0 := by
  have ha := h.toTest.factor h.pos.ne'
  rw [h.eqn,mul_zero] at ha
  rw [value p h.pos.ne',(mul_eq_zero.mp ha).resolve_left (pow_ne_zero _ h.pos.ne')]; rfl

theorem where_is {z : Plane} (hz : vel (form p) z=0) :
    z=mark p p.K ∨ z=mark p y := by
  obtain ⟨ht,hu⟩ := h.toTest.eqmark hz
  rw [hu,value p ht] at hz
  rcases h.toTest.only h.lo h.eqn ht (congrArg Prod.fst hz) with hv|hv
  · exact .inl (hu.trans (congrArg (mark p) hv))
  exact .inr (hu.trans (congrArg (mark p) hv))

theorem negative : tr (form p) (mark p y) < 0 := by
  rw [trace h.toTest h.pos.ne']
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr h.lo))
    (sub_pos.mpr (h.shape.opp.1.trans h.pos))) h.pos

theorem zero : vel (cage p).p.make (side p y) = 0 := by
  unfold side; rw [neg_div,side_vel]
  change ((vel _ (mark p y)).1,-(vel _ (mark p y)).2)=0
  simp [h.mark_eq]

theorem cage_marks {z : Plane} (hz : vel (cage p).p.make z=0) :
    z=side p p.K ∨ z=side p y := by
  have ha := side_vel p (-z.1) z.2
  simp only [neg_neg,Prod.mk.eta,hz] at ha
  have he : vel (form p) (-z.1,z.2) = 0 := by
    have hb := congrArg Prod.fst ha.symm
    have hc := congrArg Prod.snd ha.symm
    exact Prod.ext hb (neg_eq_zero.mp hc)
  have HB (x : ℝ) (hx : (-z.1,z.2)=mark p x) : z=side p x := by
    simpa [mark,side,neg_div] using congrArg (fun a : Plane => (-a.1,a.2)) hx
  exact (h.where_is he).imp (HB _) (HB _)

theorem finite : (zeros (cage p).p.make).Finite := by
  apply (Set.toFinite {side p p.K,side p y}).subset
  intro z hz
  exact h.cage_marks hz

end Root
end Chambers.Opposite