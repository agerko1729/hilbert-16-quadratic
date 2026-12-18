import CrowdPose261
import CrowdStaff261
/-! The angular path, with all four simple zeros fixed.
We use the calculations of SecRotor261. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd.Lobe
open Chambers.Affine Node
open SecPair.Base
variable {P : SecPair.Base} {s t : ℝ} (w : Lobe P)
include w

theorem norm (t : ℝ) : 0<determinant (P.B t) := by
  rw [normB]
  by_cases ht : t=0
  · simp [ht]
  have hu : 0<P.u-P.x^2/4 := by linarith only [w.definite]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sq_pos_of_ne_zero ht) hu)

theorem positiveFactor : (-P.x/P.u)^2<4*(1/P.u) := by
  have hu := w.up
  field_simp
  linarith only [w.definite]

theorem fact (t : ℝ) : Factored (P.F t) (1/P.u) (-P.x/P.u) := by
  refine ⟨-P.u*(1-t+t*P.x/2), P.u*((1-t-t*P.x/2)*P.r+t*P.v),?_⟩
  intro p
  rw [ang,F,SaddleForm.left_spec]
  have hu := w.up.ne'
  simp [B,W,SecWeak.S,act,hom,Q,a,h,d,SecWeak.H,SecWeak.A]
  field_simp
  ring

theorem infinity (t : ℝ) : ¬badInfinity (P.F t) ∧ angularTag (P.F t)=1 := by
  have hl := left_regular (w.norm t).ne' (leading_of_good_infinity w.inf)
  have ht := Node.factored_delta (w.fact t) w.positiveFactor hl
  exact ⟨infinity_regular hl ht.ne,ite_eq_right ht.not_gt⟩

theorem leading (t : ℝ) : leadingTag (P.F t)=2 := (left_tag (w.norm t) _).trans w.lead

theorem rising (ht : s<t) : Wheel.Turns (P.F t) (P.F s) := by
  intro p
  simp only [F,SaddleForm.vel_left]
  by_cases hn : vel P.W p=0
  · exact .inl (by rw [hn,act_zero,act_zero];exact ⟨rfl,rfl⟩)
  right
  rw [turns]
  have h : SecWeak.Gap 1 P.u (-P.x) := ⟨one_pos,by simpa using w.definite⟩
  exact mul_pos (sub_pos.mpr ht) (by simpa [SecWeak.D,R,sub_eq_add_neg] using h.pos hn)


theorem fixed (t : ℝ) (z : Plane) : vel (P.F t) z=0 ↔ vel P.W z=0 := by
  change z∈Chambers.zeros (leftPair P.W (P.B t)) ↔ z∈Chambers.zeros P.W
  rw [Node.left_zeros (w.norm t).ne']

theorem unfolds (t : ℝ) : SimpleZeros (P.F t) := by
  intro z hz;rw [F,SaddleForm.det_left]
  exact mul_ne_zero (w.norm t).ne' (w.simple z ((w.fixed t z).mp hz))
theorem filled (t : ℝ) : Full (P.F t) :=
  fun z v he=>w.full z v fun x hx=>he x ((w.fixed _ _).mpr hx)
theorem base (t : ℝ) : TurnBase (P.F t) (1/P.u) (-P.x/P.u) :=
  ⟨(w.infinity _).1,w.leading _,(w.infinity _).2,w.positiveFactor,w.fact _⟩
theorem at_zero : TurnBase P.W (1/P.u) (-P.x/P.u) := by simpa [P.begin] using w.base 0
theorem chart : Map P (seen (1/P.u) P.W) 1 (frame (1/P.u) P.W) (startAt (1/P.u) P.W) :=
  ⟨w,w.at_zero.model,one_pos,w.at_zero.direct,by simpa using w.at_zero.push⟩
end Chambers.Fence.Crowd.Lobe
