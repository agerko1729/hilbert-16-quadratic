import Coordinates261

/-! The quadratic form is applied to the velocity, so its derivative
stays positive at nearby moving points even if the zero moves. For
nonsaddles the form itself has constant weak sign on all velocities. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Local
open Lyap

structure Form where
  a : ℝ
  b : ℝ
  d : ℝ

def Form.eval (H : Form) (x y : Plane) : ℝ :=
  H.a*x.1*y.1 + H.b*(x.1*y.2+x.2*y.1) + H.d*x.2*y.2

def square (x : Plane) : ℝ := x.1^2+x.2^2

theorem square_pos {x : Plane} (h : x ≠ 0) : 0 < square x := by
  have h' : (x,(0:ℝ)) ≠ 0 := fun e => h (congrArg Prod.fst e)
  simpa [square,dot,pow_two] using dot_pos h'

def Mat.form (A : Mat) : Form :=
  if A.det < 0 then ⟨A.a-A.d, A.b+A.c, A.d-A.a⟩
  else ⟨A.trace*(A.d^2+A.c^2+A.det), -A.trace*(A.b*A.d+A.a*A.c),
    A.trace*(A.a^2+A.b^2+A.det)⟩

theorem Mat.positive (A : Mat) (h : A.det < 0 ∨ (0 < A.det ∧ A.trace ≠ 0))
    {x : Plane} (hx : x ≠ 0) : 0 < A.form.eval x (A.eval x) := by
  have hx' := square_pos hx
  rcases h with h|⟨h,ht⟩
  · have he : A.form.eval x (A.eval x) = square (A.eval x) - A.det * square x := by
      rw [Mat.form,ite_eq_left h]
      simp only [Form.eval,Mat.eval,square,Mat.det]
      ring
    have hp : 0 ≤ square (A.eval x) := by unfold square; positivity
    rw [he]
    linarith [mul_neg_of_neg_of_pos h hx']
  · have he : A.form.eval x (A.eval x) = A.trace^2 * A.det * square x := by
      rw [Mat.form,ite_eq_right h.not_gt]
      simp only [Form.eval,Mat.eval,square,Mat.det,Mat.trace]
      ring
    rw [he]
    exact mul_pos (mul_pos (sq_pos_of_ne_zero ht) h) hx'

theorem Mat.weak_sign (A : Mat) (h : 0 ≤ A.det) :
    (∀ x, 0 ≤ A.form.eval x x) ∨ (∀ x, A.form.eval x x ≤ 0) := by
  have he (x : Plane) : A.form.eval x x = A.trace *
      ((A.d*x.1 - A.b*x.2)^2 + (A.c*x.1 - A.a*x.2)^2 + A.det * square x) := by
    rw [Mat.form,ite_eq_right h.not_gt]
    simp only [Form.eval,square]
    ring
  have hp (x : Plane) : 0 ≤ (A.d*x.1-A.b*x.2)^2 + (A.c*x.1-A.a*x.2)^2 +
      A.det * square x := by unfold square; positivity
  rcases le_total 0 A.trace with ht|ht
  · left; intro x; rw [he]; exact mul_nonneg ht (hp x)
  · right; intro x; rw [he]; exact mul_nonpos_of_nonpos_of_nonneg ht (hp x)

theorem Form.derivative (H : Form) {x : ℝ → Plane} {u t} (h : HasDerivAt x u t) :
    HasDerivAt (fun t => H.eval (x t) (x t)) (2*H.eval (x t) u) t := by
  have h₁ : HasDerivAt (fun t => (x t).1) u.1 t := by simpa using h.hasFDerivAt.fst.hasDerivAt
  have h₂ : HasDerivAt (fun t => (x t).2) u.2 t := by simpa using h.hasFDerivAt.snd.hasDerivAt
  convert! ((((h₁.const_mul H.a).mul h₁).add
    (((h₁.mul h₂).add (h₂.mul h₁)).const_mul H.b)).add ((h₂.const_mul H.d).mul h₂)) using 1
  unfold Form.eval
  ring

namespace Coordinates
variable {f : Coeff} {p : Space} (C : Coordinates f p)

def Q (g : Coeff) (w : Space) : ℝ :=
  C.A.form.eval (C.proj (compact g w)) (C.proj (compact g w))

def test (z : Coeff × Space) (u : Space) : ℝ :=
  C.A.form.eval (C.proj u) (C.proj (compactD z.1 z.2 u))

theorem Q_cont (g : Coeff) : Continuous (C.Q g) := by
  have h := C.cont
  unfold Q Form.eval compact radial hom
  fun_prop

theorem test_cont : Continuous (fun z : (Coeff × Space) × Space => C.test z.1 z.2) := by
  have h := C.cont
  unfold test Form.eval compactD homD radial radD hom
  fun_prop

theorem test_scale (z : Coeff × Space) (u : Space) (r : ℝ) :
    C.test z (r • u) = r^2 * C.test z u := by
  have he : compactD z.1 z.2 (r • u) = r • compactD z.1 z.2 u := by
    rw [← derivative_compact, ← derivative_compact,map_smul]
  simp [test,he,C.scale,Form.eval]
  ring

theorem rate {g : Coeff} {x : ℝ → Space} (hx : Trajectory g x) (t : ℝ) :
    HasDerivAt (C.Q g ∘ x) (2 * C.test (g,x t) (compact g (x t))) t :=
  C.A.form.derivative (C.mapD (compact_rate g (hx.ode t)))

theorem robust : ∀ᶠ z in 𝓝 (f,p), ∀ u : Space, u ≠ 0 → dot z.2 u = 0 → 0 < C.test z u := by
  have h : ∀ᶠ z in 𝓝 (f,p), ∀ u ∈ Metric.sphere (0:Space) 1,
      dot z.2 u = 0 → 0 < C.test z u := by
    apply (isCompact_sphere (0:Space) 1).eventually_forall_of_forall_eventually
    intro u hu
    by_cases he : dot p u = 0
    · have hp : 0 < C.test (f,p) u := by
        unfold test
        rw [C.act _ he]
        exact C.A.positive C.hyp (fun hh => by rw [C.inj u he hh] at hu; simp at hu)
      filter_upwards [(C.test_cont.tendsto ((f,p),u)).eventually (eventually_gt_nhds hp)] with z hz _
      exact hz
    · have h' : Continuous (fun z : (Coeff × Space) × Space => dot z.1.2 z.2) := by
        unfold dot; fun_prop
      filter_upwards [h'.continuousAt.eventually_ne he] with z hz hh
      exact (hz hh).elim
  filter_upwards [h] with z hz u hu ht
  let r := ‖u‖⁻¹
  have hr := inv_pos.mpr (norm_pos_iff.mpr hu)
  have he : dot z.2 (r • u) = 0 := by
    have he' := dot_scale 1 r z.2 u
    simpa [ht] using he'
  have hh := hz (r • u) (by simp [r,norm_smul,hu]) he
  rw [C.test_scale] at hh
  exact (mul_pos_iff_of_pos_left (sq_pos_of_pos hr)).mp hh

theorem near : ∃ N ∈ 𝓝 f, ∃ S ∈ 𝓝 p,
    ∀ g ∈ N, ∀ x, Trajectory g x → ∀ t, x t ∈ S → 0 < deriv (C.Q g ∘ x) t := by
  obtain ⟨N,hN,S,hS,h⟩ := mem_nhds_prod_iff.mp C.robust
  refine ⟨N,hN,S,hS,?_⟩
  intro g hg x hx t ht
  rw [(C.rate hx t).deriv]
  exact mul_pos two_pos (h (show (g,x t) ∈ N ×ˢ S from ⟨hg,ht⟩) _
    (hx.moving t) (tangent_compact g _ (hx.mem t)))

theorem zero (hp : compact f p = 0) : C.Q f p = 0 := by
  have he : C.proj 0 = 0 := by simpa using C.scale 0 p
  simp [Q,hp,he,Form.eval]

end Coordinates
end Chambers.Local
