import Normalize261

/-! Marked equilibria with trace one at the origin.
The normalization applies in particular to clockwise source foci. -/
open Set Function
noncomputable section
namespace Chambers.Affine

abbrev Parameters := Fin 5 → ℝ

/-- Coordinates a, b, c, u, v of the two families in §1. -/
def family (σ : ℝ) (w : Parameters) : Coeff :=
  ![0,w 0,w 1,w 3,w 4,-σ,0,w 2,1-w 0,0,1+w 3,w 4]

def coords (f : Coeff) : Parameters := ![f 1,f 2,f 7,f 3,f 4]

theorem coords_family (σ : ℝ) (w : Parameters) : coords (family σ w) = w := by
  funext i
  fin_cases i <;> rfl

theorem family_cont (σ : ℝ) : Continuous (family σ) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [family] <;> fun_prop

theorem coords_cont : Continuous coords := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [coords] <;> fun_prop

def Centered (f : Coeff) : Prop := vel f 0 = 0 ∧ tr f 0 = 1

variable {M : Matrix2} {u p : Plane} {f g : Coeff} {σ : ℝ}

theorem family_spec (σ : ℝ) (w : Parameters) :
    Centered (family σ w) ∧ AngularNormal σ (family σ w) := by
  simp [Centered,vel,hom,tr,family,AngularNormal]

theorem family_inverse (hc : Centered f) (ha : AngularNormal σ f) :
    family σ (coords f) = f := by
  obtain ⟨h₁,h₂⟩ := hc
  obtain ⟨ha,hb,hc,hd⟩ := ha
  have h₀ := congrArg Prod.fst h₁
  have h₆ := congrArg Prod.snd h₁
  simp [vel,hom] at h₀ h₆
  simp [tr] at h₂
  funext i
  fin_cases i <;> simp [coords,family,h₀,h₆,ha,hb,hc,hd]
  linarith

theorem Pushes.centered (h : Pushes M 0 f g) (hf : Centered f) : Centered g := by
  have ht := (h.eigenvalues 0).1
  have hv := h.forward 0
  simp only [act_zero, add_zero,hf.1,hf.2] at ht hv
  exact ⟨hv,ht⟩

/-- CW is a signed quadratic form at the mark. It is used only for
choosing the sense of rotation, never to infer existence of an orbit. -/
def CW (f : Coeff) (p : Plane) : Prop :=
  ∀ v : Plane, v ≠ 0 → wedge v (act (jac f p) v) < 0

theorem CW.of_focus (ht : (tr f p)^2 < 4*det f p) (hb : 0 < (jac f p).2.1) :
    CW f p := by
  intro v hv
  let A := jac f p
  have hdisc : trace A ^ 2 < 4 * determinant A := by
    simpa only [A,trace_jac,determinant_jac] using ht
  by_cases hx : v.1 = 0
  · have hy : v.2 ≠ 0 := by intro h; exact hv (Prod.ext hx h)
    have hp := mul_pos hb (sq_pos_of_ne_zero hy)
    simp [act,wedge,hx]
    linarith only [hp]
  have hq : (trace A ^ 2 - 4 * determinant A) * v.1 ^ 2 < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr hdisc) (sq_pos_of_ne_zero hx)
  have he : (4*A.2.1) * wedge v (act A v) =
      (trace A ^ 2 - 4 * determinant A) * v.1 ^ 2 -
        ((A.2.2-A.1.1)*v.1 - 2*A.2.1*v.2)^2 := by
    unfold trace determinant wedge act
    ring
  have hneg : (4*A.2.1) * wedge v (act A v) < 0 := by
    rw [he]
    exact lt_of_le_of_lt (sub_le_self _ (sq_nonneg _)) hq
  exact neg_of_mul_neg_right hneg (mul_nonneg (by norm_num) hb.le)

theorem CW.axes (h : CW f 0) : 0 < f 2 ∧ f 7 < 0 := by
  have hb := h (0,1) (by simp)
  have hc := h (1,0) (by simp)
  simpa [act,jac,wedge] using And.intro hb hc

theorem Pushes.rotation (h : Pushes M u f g) (hm : 0 < determinant M)
    (hc : CW f p) : CW g (act M p+u) := by
  intro w hw
  let v := act (inv M) w
  have hv : w = act M v := (act_inv M w hm.ne').symm
  have hn : v ≠ 0 := by intro he; exact hw (by rw [hv,he,act_zero])
  rw [hv,←act_comp (jac g (act M p + u)) M v,h.derivative,act_comp,act_wedge]
  exact mul_neg_of_pos_of_neg hm (hc v hn)

theorem CW.scale {c : ℝ} (h : CW f p) (hc : 0 < c) : CW (c • f) p := by
  intro v hv
  have he : wedge v (act (jac (c • f) p) v) = c * wedge v (act (jac f p) v) := by
    simp [wedge,act,jac]
    ring
  exact he.trans_lt (mul_neg_of_pos_of_neg hc (h v hv))

theorem id_pos : 0 < determinant Id2 := by norm_num [Id2,determinant,wedge]

def center (f : Coeff) (p : Plane) := (tr f p)⁻¹ • change Id2 (-p) f

theorem center_spec (hv : vel f p = 0) (ht : 0 < tr f p) : Centered (center f p) := by
  have h := change_spec Id2 (-p) f id_pos.ne'
  have he : vel (change Id2 (-p) f) 0 = 0 := by
    simpa [act_id,hv] using h.forward p
  have hs : tr (change Id2 (-p) f) 0 = tr f p := by
    simpa [act_id] using (h.eigenvalues p).1
  constructor
  · change hom ((tr f p)⁻¹ • _) 0 1 = 0
    rw [smul_hom,show hom _ 0 1 = 0 from he,smul_zero]
  · rw [center,smul_tr,hs,inv_mul_cancel₀ ht.ne']

theorem center_joined (hf : f ∈ U) (ht : 0 < tr f p) : JoinedIn U f (center f p) := by
  have h := joined_change id_pos (-p) hf
  exact h.trans (joined_scale h.target_mem (inv_pos.mpr ht))

theorem CW.center (h : CW f p) (ht : 0 < tr f p) : CW (Affine.center f p) 0 := by
  have he := (change_spec Id2 (-p) f id_pos.ne').rotation id_pos h
  rw [act_id,add_neg_cancel] at he
  exact he.scale (inv_pos.mpr ht)

theorem sigma_joined {f g : Coeff} (h : JoinedIn U f g) : sigma f = sigma g := by
  unfold sigma
  have he : angularTag f = angularTag g :=
    (tags_eq (a := ⟨f,h.source_mem⟩) (b := ⟨g,h.target_mem⟩)
      (mk_eq_of_joined h.joined_subtype)).1
  rw [he]

/-- Every regular field with a marked clockwise source focus has a
representative in the corresponding trace-one family. -/
theorem normalize_mark (hf : f ∈ U) (hv : vel f p = 0) (ht : 0 < tr f p)
    (hc : CW f p) :
    ∃ w : Parameters, 0 < w 1 ∧ w 2 < 0 ∧
      CW (family (sigma f) w) 0 ∧ JoinedIn U f (family (sigma f) w) := by
  let g := center f p
  have h₁ : JoinedIn U f g := center_joined hf ht
  obtain ⟨M,hm,hma,h₂⟩ := normalize h₁.target_mem
  let k := change M 0 g
  have hp := change_spec M 0 g hm.ne'
  have hz : Centered k := hp.centered (center_spec hv ht)
  have hr : CW k 0 := by simpa only [act_zero,add_zero] using hp.rotation hm (hc.center ht)
  refine ⟨coords k, hr.axes.1, hr.axes.2, ?_⟩
  rw [sigma_joined h₁, family_inverse hz hma]
  exact ⟨hr, h₁.trans h₂⟩

end Chambers.Affine
