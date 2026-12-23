module

public import FourCycles.AffineVariation
public import FourCycles.Flow
public import FourCycles.Geometry
public import FourCycles.PerkoChart

@[expose] public section

/-!
# Five parameters for a quadratic field with two distinguished equilibria

Fix the equilibria at 0 and (1,0), and prescribe the linear part at 0 to
be a scalar plus the clockwise quarter turn. Distinguish the two points
intrinsically by comparing the square of the trace with the determinant.
In this range even an affine change with signed time rescaling cannot
identify two different parameter vectors.
-/

namespace FourCycles
open Set Perko Retention
noncomputable section

namespace Perko.Mat

variable {F G : Field} {A : Mat} {b : Plane} {s : ℝ}

/-- Linearization of an affine change, computed by a central difference,
which is exact for a quadratic field. -/
theorem jac_change
    (he : ∀ z, G.eval (A.apply z + b) = s • A.apply (F.eval z)) (z v : Plane) :
    jac G (A.apply z + b) (A.apply v) = s • A.apply (jac F z v) := by
  have diff (H : Field) (p q : Plane) :
      H.eval (p + q) - H.eval (p - q) = (2:ℝ) • jac H p q := by
    apply Prod.ext <;> dsimp [Field.eval,Poly.eval,jac,Poly.dx,Poly.dy] <;> ring
  have hu (u : Plane) : G.eval (A.linear u + b) = s • A.linear (F.eval u) := he u
  have hh := congrArg (fun p => s • A.linear p) (diff F z v)
  simp only [map_sub,smul_sub,← hu,map_add,map_smul] at hh
  rw [show A.linear z + A.linear v + b = A.linear z + b + A.linear v by abel,
      show A.linear z - A.linear v + b = A.linear z + b - A.linear v by abel,
      diff, smul_comm s] at hh
  exact smul_right_injective Plane (show (2:ℝ) ≠ 0 by norm_num) hh

/-- The scale factor can have either sign. -/
theorem trace_det_change (hA : A.det ≠ 0)
    (he : ∀ z, G.eval (A.apply z + b) = s • A.apply (F.eval z)) (z : Plane) :
    G.trace (A.apply z + b) = s * F.trace z ∧
    G.det (A.apply z + b) = s^2 * F.det z := by
  let p := A.apply z + b
  have h₁ : jac G p (A.apply (1,0)) = s • A.apply (jac F z (1,0)) := jac_change he z _
  have h₂ : jac G p (A.apply (0,1)) = s • A.apply (jac F z (0,1)) := jac_change he z _
  constructor
  · apply mul_right_cancel₀ hA
    change G.trace p * A.det = _
    have ha := congrArg Prod.fst h₁
    have hb := congrArg Prod.snd h₁
    have hc := congrArg Prod.fst h₂
    have hd := congrArg Prod.snd h₂
    dsimp [jac,apply,Field.trace,det] at ha hb hc hd ⊢
    linear_combination A.d * ha - A.b * hb - A.c * hc + A.a * hd
  · apply mul_right_cancel₀ hA
    calc
      G.det p * A.det =
          wedge (jac G p (A.apply (1,0))) (jac G p (A.apply (0,1))) := by
        dsimp [Field.det,det,wedge,apply,jac]
        ring
      _ = s^2 * F.det z * A.det := by
        rw [h₁,h₂]
        dsimp [Field.det,det,wedge,apply,jac]
        ring

end Perko.Mat

namespace TwoFocus

abbrev Params := Fin 5 → ℝ

def form (p : Params) : Field :=
  ⟨⟨-p 0,p 1,p 2,p 0,1,0⟩,⟨1,p 3,p 4,-1,p 0,0⟩⟩

theorem coefficients_continuous : Continuous (fun p => Flow.coefficients (form p)) := by
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp [Flow.coefficients,form] <;> fun_prop

/-- An asymmetric condition on the two linearizations labels the
equilibria independently of any choice of coordinates. -/
def Regular (p : Params) : Prop :=
  p 0 < 0 ∧ (form p).trace 0 ^ 2 < (form p).det 0 ∧
  (form p).det (1,0) < (form p).trace (1,0) ^ 2 ∧
  (form p).trace (1,0) ^ 2 < 4 * (form p).det (1,0)

theorem zero (p : Params) : (form p).eval 0 = 0 := by
  simp [form,Field.eval,Poly.eval]

theorem one (p : Params) : (form p).eval (1,0) = 0 := by
  simp [form,Field.eval,Poly.eval]

theorem good_pair {p : Params} (hp : Regular p) : (form p).good = {0,(1,0)} := by
  have h₀ : (0:Plane) ∈ (form p).good :=
    ⟨zero p,by linarith only [hp.2.1,sq_nonneg ((form p).trace 0)]⟩
  have h₁ : ((1,0):Plane) ∈ (form p).good := ⟨one p,hp.2.2.2⟩
  have hne : (0:Plane) ≠ (1,0) := by simp [Prod.ext_iff]
  refine ((Set.toFinite ({0,(1,0)} : Set Plane)).eq_of_subset_of_encard_le
    (insert_subset h₀ (singleton_subset_iff.mpr h₁)) ?_).symm
  rw [encard_pair hne]
  exact good_two _

theorem trace_zero (p : Params) : (form p).trace 0 = 2 * p 0 := by
  simp [form,Field.trace,Poly.dx,Poly.dy,two_mul]

theorem det_zero (p : Params) : (form p).det 0 = (p 0)^2 + 1 := by
  simp [form,Field.det,Poly.dx,Poly.dy,sq]

private theorem eval_injective {p q : Params} (he : ∀ z, (form q).eval z = (form p).eval z)
    (h : q 0 = p 0) : p = q := by
  have e := he (0,1)
  have f := he (1,1)
  simp [form,Field.eval,Poly.eval,h,Prod.ext_iff] at e f
  rw [e.1,e.2] at f
  simp only [add_left_inj,add_right_inj] at f
  funext i
  fin_cases i
  · exact h.symm
  · exact f.1.symm
  · exact e.1.symm
  · exact f.2.symm
  · exact e.2.symm

/-- A change of affine coordinates, even with a nonzero constant change
of time, is unique on the regular part of this five-parameter family. -/
theorem rigid {p q : Params} (hp : Regular p) (hq : Regular q)
    {A : Mat} (hA : A.det ≠ 0) {s : ℝ} (hs : s ≠ 0) {b : Plane}
    (he : ∀ z, (form q).eval (A.apply z + b) = s • A.apply ((form p).eval z)) :
    p = q ∧ A.apply = id ∧ b = 0 ∧ s = 1 := by
  have hs2 := sq_pos_of_ne_zero hs
  have good (z : Plane) (hz : z ∈ (form p).good) : A.apply z + b ∈ (form q).good := by
    obtain ⟨ht,hd⟩ := Mat.trace_det_change hA he z
    refine ⟨by rw [he,hz.1]; simp [Mat.apply],?_⟩
    rw [ht,hd,mul_pow]
    linarith only [mul_lt_mul_of_pos_left hz.2 hs2]
  have h₀ := good 0 (by rw [good_pair hp]; simp)
  have h₁ := good (1,0) (by rw [good_pair hp]; simp)
  rw [good_pair hq,mem_insert_iff,mem_singleton_iff] at h₀ h₁
  have hz : A.apply 0 + b = 0 := h₀.resolve_right fun h => by
    obtain ⟨ht,hd⟩ := Mat.trace_det_change hA he 0
    rw [h] at ht hd
    have hlt := hq.2.2.1
    rw [ht,hd,mul_pow] at hlt
    exact (mul_lt_mul_of_pos_left hp.2.1 hs2).not_ge hlt.le
  have ho : A.apply (1,0) + b = (1,0) := h₁.resolve_left fun h => by
    obtain ⟨ht,hd⟩ := Mat.trace_det_change hA he (1,0)
    rw [h] at ht hd
    have hlt := hq.2.1
    rw [ht,hd,mul_pow] at hlt
    exact (mul_lt_mul_of_pos_left hp.2.2.1 hs2).not_ge hlt.le
  have hb : b = 0 := by simpa [show A.apply 0 = 0 from map_zero A.linear] using hz
  obtain ⟨ht,hd⟩ := Mat.trace_det_change hA he 0
  rw [hz,trace_zero,trace_zero] at ht
  rw [hz,det_zero,det_zero] at hd
  have ht' : q 0 = s * p 0 := by linarith only [ht]
  have hsq : s^2 = 1 := by rw [ht',mul_pow] at hd; linarith only [hd]
  have hs' : s = 1 := by
    rcases sq_eq_one_iff.mp hsq with h|h
    · exact h
    · rw [h] at ht'
      linarith only [hp.1,hq.1,ht']
  rw [hs',one_mul] at ht'
  have hv := Mat.jac_change he 0 (1,0)
  rw [hz,show A.apply (1,0) = (1,0) by simpa only [hb,add_zero] using ho,hs',one_smul] at hv
  simp [hb,Mat.apply,Prod.ext_iff] at ho
  simp [jac,form,Poly.dx,Poly.dy,Mat.apply,ho.1,ho.2,ht',Prod.ext_iff] at hv
  have hi : A.apply = id := by
    funext z
    apply Prod.ext <;> simp [Mat.apply,ho.1,ho.2,hv.1,hv.2.symm]
  rw [hi,hb,hs'] at he
  exact ⟨eval_injective (fun z => by simpa using he z) ht',hi,hb,hs'⟩

end TwoFocus
end
end FourCycles
