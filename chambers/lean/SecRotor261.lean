import SecRoot261
import SecProject261
import NodalRegular261

/-! Angular rotation in secant coordinates. The outward
generator is scaled to have lower left entry −1. The
parameter t compactifies the tangent of the rotation angle. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecPair
open Chambers.Affine Node Node.Elliptic

abbrev Base := (ℝ × ℝ) × (ℝ × ℝ)
namespace Base
variable (P : Base)
def x := P.1.1
def u := P.1.2
def r := P.2.1
def v := P.2.2
def d := P.x+P.r
def a := SecWeak.A P.x P.u P.r P.v
def h := SecWeak.H P.x P.u P.r
def first := SecWeak.E P.x P.u P.r P.v
def W := SecWeak.S P.a P.v (-P.h) (-P.d)
def Valid := P.x^2<4*P.u ∧ SecWeak.Gap P.a P.v P.h
def B (t : ℝ) : Matrix2 := ((1-t-t*P.x/2,-t),(t*P.u,1-t+t*P.x/2))
def F (t : ℝ) := leftPair P.W (P.B t)
def C := Real.sqrt (P.x^2+(P.u-1)^2)/2
def stop := 1/(1+P.C)
def R (p : Plane) := p.1^2-P.x*p.1*p.2+P.u*p.2^2

theorem form : P.W=SecWeak.form (-P.x) P.u (-P.r) P.v := by
  unfold W a h d SecWeak.form SecWeak.A SecWeak.H
  congr 1 <;> ring

theorem value : Hopf.first P.W 0=P.first := by
  rw [W,SecWeak.first]
  unfold SecWeak.ell first SecWeak.E a h d SecWeak.H SecWeak.A
  ring

theorem begin : P.F 0=P.W := by simp [F,B,show (((1,0),(0,1)):Matrix2)=Id2 from rfl,left_id]
theorem normB (t : ℝ) : determinant (P.B t)=(1-t)^2+t^2*(P.u-P.x^2/4) := by
  unfold B determinant wedge;ring

theorem mark (t : ℝ) : tr (P.F t) 0=t*(P.u+1) := by
  rw [←trace_jac,F,jac_left]
  simp [W,SecWeak.S,B,jac,trace,compose,act];ring

theorem saddle (t : ℝ) : vel (P.F t) (Wheel.peg 1)=0 := by
  rw [F,SaddleForm.vel_left,W,Wheel.peg,(SecWeak.other ..).1,act_zero]

theorem flow (t : ℝ) :
    tr (P.F t) (Wheel.peg 1)=(1-t)*P.d+t*(P.a-P.u+P.x/2*P.d) := by
  rw [←trace_jac,F,jac_left]
  simp [W,SecWeak.S,Wheel.peg,B,jac,trace,compose,act];ring

theorem positive : 0≤P.C := by unfold C;positivity
theorem length : 0<P.stop := by unfold stop;have h:=P.positive;positivity

theorem radius : 4*P.C^2=P.x^2+(P.u-1)^2 := by
  rw [C,div_pow,Real.sq_sqrt (by positivity)];ring

theorem test (t : ℝ) : 4*det (P.F t) 0-tr (P.F t) 0 ^2 =
    4*((1-t)^2-(t*P.C)^2) := by
  rw [mark,F,SaddleForm.det_left,W,(SecWeak.origin ..).2.2,normB]
  linear_combination t^2*P.radius

theorem turns (s t : ℝ) (p : Plane) :
    wedge (act (P.B t) p) (act (P.B s) p)=(t-s)*P.R p := by unfold B wedge act R;ring

variable {P} {s t : ℝ}
namespace Valid
variable (w : P.Valid)
include w
theorem pos : 0<P.u := by linarith only [w.1,sq_nonneg P.x]
theorem gap : SecWeak.Gap P.a P.v (-P.h) := ⟨w.2.1,by simpa using w.2.2⟩

theorem weak : Weak P.W := by
  apply w.gap.weak
  change delta P.W<0
  rw [P.form]
  exact SecWeak.angular (by simpa using w.1) _ _

theorem norm (t : ℝ) : 0<determinant (P.B t) := by
  rw [normB]
  by_cases ht : t=0
  · simp [ht]
  have hu : 0<P.u-P.x^2/4 := by linarith only [w.1]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sq_pos_of_ne_zero ht) hu)

theorem sole (t : ℝ) : Sole (P.F t) := by
  have h := w.weak.sole
  have hd := w.norm t
  refine ⟨by rw [F,SaddleForm.vel_left,h.1,act_zero],?_,?_⟩
  · rw [F,SaddleForm.det_left];exact mul_pos hd h.2.1
  intro p hp hn
  have hp : p∈zeros (leftPair P.W (P.B t)) := hp
  rw [left_zeros hd.ne'] at hp
  rw [F,SaddleForm.det_left];exact mul_neg_of_pos_of_neg hd (h.2.2 p hp hn)

theorem definite : (-P.x/P.u)^2<4*(1/P.u) := by
  have hu := w.pos
  field_simp
  linarith only [w.1]

theorem fact (t : ℝ) : Factored (P.F t) (1/P.u) (-P.x/P.u) := by
  refine ⟨-P.u*(1-t+t*P.x/2), P.u*((1-t-t*P.x/2)*P.r+t*P.v),?_⟩
  intro p
  rw [ang,F,SaddleForm.left_spec]
  have hu := w.pos.ne'
  simp [B,W,SecWeak.S,act,hom,Q,a,h,d,SecWeak.H,SecWeak.A]
  field_simp
  ring

theorem infinity (t : ℝ) : ¬badInfinity (P.F t) ∧ angularTag (P.F t)=1 := by
  have hl := left_regular (w.norm t).ne' (leading_of_good_infinity w.weak.inf)
  have ht := factored_delta (w.fact t) w.definite hl
  exact ⟨infinity_regular hl ht.ne,ite_eq_right ht.not_gt⟩

theorem leading (t : ℝ) : leadingTag (P.F t)=0 := (left_tag (w.norm t) _).trans w.weak.nodal

theorem rising (ht : s<t) : Wheel.Turns (P.F t) (P.F s) := by
  intro p
  simp only [F,SaddleForm.vel_left]
  by_cases hn : vel P.W p=0
  · exact .inl (by rw [hn,act_zero,act_zero];exact ⟨rfl,rfl⟩)
  right
  rw [turns]
  have h : SecWeak.Gap 1 P.u (-P.x) := ⟨one_pos,by simpa using w.1⟩
  exact mul_pos (sub_pos.mpr ht) (by simpa [SecWeak.D,R,sub_eq_add_neg] using h.pos hn)

end Valid
end Base
end Chambers.SecPair
