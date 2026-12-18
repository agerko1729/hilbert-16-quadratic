import Four261
import Marks261
import FourCycles.Transport

/-! Affine frame changes and constant time scalings for the upstream
definitions of isolated limit cycles and their nests. -/
open Set Function
noncomputable section
namespace Chambers.Affine

variable {M : Matrix2} {u p : Plane} {f g : Coeff}

def linear (M : Matrix2) : Plane →L[ℝ] Plane where
  toFun := act M
  map_add' := act_add M
  map_smul' r p := act_scale M p r
  cont := by unfold act; fun_prop

def map (M : Matrix2) (u : Plane) (hm : determinant M ≠ 0) : Plane ≃ₜ Plane where
  toFun p := act M p + u
  invFun p := act (inv M) (p-u)
  left_inv p := by simp [inv_act M _ hm]
  right_inv p := by simp [act_inv M _ hm]
  continuous_toFun := by unfold act; fun_prop
  continuous_invFun := by unfold act; fun_prop

theorem map_deriv (hm : determinant M ≠ 0) (u p : Plane) :
    HasFDerivAt (map M u hm) (linear M) p :=
  (linear M).hasFDerivAt.add_const u

def Pushes.conjugacy (h : Pushes M u f g) : FourCycles.Conjugacy (field f) (field g) where
  map := map M u h.nonsingular
  scale := 1
  nz := one_ne_zero
  df p := (map_deriv _ _ p).differentiableAt
  db := by
    change Differentiable ℝ (fun p => act (inv M) (p-u))
    unfold act
    fun_prop
  velocity p := by
    rw [field_eval,field_eval,(map_deriv _ _ p).fderiv,one_smul]
    exact h.forward p

def clockChange (f : Coeff) (r : ℝ) (hr : r ≠ 0) : FourCycles.Conjugacy (field f) (field (r • f)) where
  map := Homeomorph.refl _
  scale := r
  nz := hr
  df := differentiable_id
  db := differentiable_id
  velocity p := by
    rw [field_eval,field_eval]
    change hom (r • f) p 1 = r • fderiv ℝ id p (hom f p 1)
    rw [smul_hom,fderiv_id]
    rfl

def sizes (f : Coeff) (p : Plane) : ℕ∞ × ℕ∞ :=
  ((field f).cycles.encard, ((field f).nest p).encard)

theorem Pushes.sizes_eq (h : Pushes M u f g) (p : Plane) :
    sizes f p = sizes g (act M p+u) :=
  Prod.ext h.conjugacy.cycle_count (h.conjugacy.nest_count p)

theorem sizes_scale {r : ℝ} (hr : r ≠ 0) (f : Coeff) (p : Plane) :
    sizes f p = sizes (r • f) p :=
  Prod.ext (clockChange f r hr).cycle_count ((clockChange f r hr).nest_count p)

theorem sizes_center (ht : 0 < tr f p) : sizes f p = sizes (center f p) 0 := by
  have he := (change_spec Id2 (-p) f id_pos.ne').sizes_eq p
  rw [act_id,add_neg_cancel] at he
  exact he.trans (sizes_scale (inv_ne_zero ht.ne') _ _)

/-- Preservation of the *actual* nest and total cycle counts in
the marked normalization. No size is supplied as a hypothesis. -/
theorem normalize_sizes (hf : f ∈ U) (hv : vel f p = 0) (ht : 0 < tr f p)
    (hc : CW f p) :
    ∃ w : Parameters, 0 < w 1 ∧ w 2 < 0 ∧
      CW (family (sigma f) w) 0 ∧ JoinedIn U f (family (sigma f) w) ∧
      sizes f p = sizes (family (sigma f) w) 0 := by
  let g := center f p
  have h₁ : JoinedIn U f g := center_joined hf ht
  obtain ⟨M,hm,hma,h₂⟩ := normalize h₁.target_mem
  let k := change M 0 g
  have hp := change_spec M 0 g hm.ne'
  have hz : Centered k := hp.centered (center_spec hv ht)
  have hr : CW k 0 := by simpa only [act_zero,add_zero] using hp.rotation hm (hc.center ht)
  refine ⟨coords k, hr.axes.1, hr.axes.2, ?_⟩
  rw [sigma_joined h₁, family_inverse hz hma]
  exact ⟨hr, h₁.trans h₂, (sizes_center ht).trans
    (by simpa only [act_zero,add_zero] using hp.sizes_eq 0)⟩

end Chambers.Affine
