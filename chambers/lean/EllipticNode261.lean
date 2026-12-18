import Source261

/-!
# Elliptic turns in the one-direction case

The definite quadratic factor determines a complex structure up
to scale. Adding a multiple of that matrix to the identity
preserves the factor. This gives a polynomial path in place of a
trigonometric parameterization of the same rotation with rescaling.
-/
open Set
noncomputable section
namespace Chambers.Node.Elliptic
open Chambers.Affine

def D (a b : ℝ) := a-(b/2)^2
def M (a b t : ℝ) : Matrix2 := ((1-t*b/2,t*a),(-t,1+t*b/2))
def rate (a b : ℝ) (A : Matrix2) := a*A.2.1 - A.1.2 - b/2*(A.1.1-A.2.2)

theorem D_pos {a b : ℝ} (h : b^2 < 4*a) : 0 < D a b := by
  unfold D; nlinarith only [h]

theorem unit (a b : ℝ) : M a b 0 = Id2 := by simp [M,Id2]

theorem detM (a b t : ℝ) : determinant (M a b t) = 1+t^2 * D a b := by
  unfold determinant M wedge D; ring

theorem detM_pos {a b : ℝ} (hd : b^2 < 4*a) (t : ℝ) : 0 < determinant (M a b t) := by
  rw [detM]
  have hh := D_pos hd
  positivity

theorem sign (a b t : ℝ) (v : Plane) :
    wedge (act (M a b t) v) v = -(t*Q a b v) := by unfold act M wedge Q; ring

theorem slope (a b t : ℝ) (A : Matrix2) :
    trace (compose (M a b t) A) = trace A + t*rate a b A := by
  unfold trace compose M act rate
  ring

theorem flow (a b t : ℝ) (A : Matrix2) :
    rate a b (compose (M a b t) A) = rate a b A - t*(D a b*trace A) := by
  unfold trace compose M act rate D
  ring

theorem rate_sign {a b : ℝ} (hd : b^2 < 4*a) {A : Matrix2} (hf : Focus A) :
    0 < A.1.2*(-rate a b A) := by
  have hc := hf.offdiag
  have hD := D_pos hd
  have hb : 0 < A.2.1 * rate a b A := by
    have hh := mul_nonneg hD.le (sq_nonneg A.2.1)
    unfold Focus trace determinant wedge at hf
    unfold D at hh
    unfold rate
    nlinarith only [hh,hf,sq_nonneg (A.1.1-A.2.2-b*A.2.1)]
  have hu := Pair.Patch.sign_cross (k:=A.2.1) (show 0 < A.2.1*(-A.1.2) by linarith only [hc]) hb
  linarith only [hu]

theorem factor {f : Coeff} {a b : ℝ} (h : Factored f a b) (t : ℝ) :
    Factored (leftPair f (M a b t)) a b := by
  obtain ⟨u,v,h⟩ := h
  have hp := h (1,0)
  have hq := h (0,1)
  have hr := h (1,1)
  have hs := h (-1,1)
  simp only [ang_cubic,Q,Binary.cubic] at hp hq hr hs
  have h₁ : f 9 = a*u := by linarith only [hp]
  have h₂ : f 10 = f 3 + a*v+b*u := by linarith only [hr,hs,hq]
  have h₃ : f 11 = f 4 + u+b*v := by linarith only [hr,hs,hp]
  have h₄ : f 5 = -v := by linarith only [hq]
  refine ⟨u+t*(f 3+b/2*u),v+t*(f 4+u+b/2*v),?_⟩
  intro p
  rw [ang,SaddleForm.left_spec]
  unfold M Q act hom
  rw [h₁,h₂,h₃,h₄]
  ring

theorem roots {f : Coeff} {a b : ℝ} (h : Factored f a b) (hd : b^2 < 4*a)
    (hl : LeadingRegular f) (t : ℝ) :
    ¬badInfinity (leftPair f (M a b t)) ∧ angularTag (leftPair f (M a b t)) = 1 := by
  have hh := left_regular (detM_pos hd t).ne' hl
  have ht := factored_delta (factor h t) hd hh
  exact ⟨infinity_regular hh ht.ne,ite_eq_right ht.not_gt⟩

theorem reach {f : Coeff} {p : Plane} (h : Source f p) (hf : Focus (jac f p))
    (hi : ¬badInfinity f) (hn : angularTag f = 1) :
    ∃ g, At g p ∧ JoinedIn (turnRegion f p) f g := by
  obtain ⟨hl,hδ⟩ := (infinity_regular_iff _).mp hi
  have hdn : delta f < 0 := by
    rcases lt_or_gt_of_ne hδ with hh|hh
    · exact hh
    · have hh' : angularTag f = 3 := ite_eq_left hh
      omega
  obtain ⟨a,b,hd,hfac⟩ := has_Q hdn
  let A := jac f p
  let m := rate a b A
  have hm : 0 < A.1.2*(-m) := rate_sign hd hf
  have ht : 0 < trace A := h.2.2.1
  have hk : 0 < D a b*trace A := mul_pos (D_pos hd) ht
  let u := m/(D a b*trace A)
  have hu : u*(D a b*trace A) = m := div_mul_cancel₀ _ hk.ne'
  have hum : 0 ≤ u*m := by
    unfold u
    rw [div_mul_eq_mul_div]
    exact div_nonneg (mul_self_nonneg _) hk.le
  have hua : 0 < A.1.2*(-u) := by
    unfold u
    rw [←neg_div,←mul_div_assoc]
    exact div_pos hm hk
  let F := fun t : ℝ => leftPair f (M a b (t*u))
  have hF : Continuous F := SaddleForm.left_cont continuous_const (by unfold M; fun_prop)
  have hj : JoinedIn (turnRegion f p) f (leftPair f (M a b u)) := by
    apply JoinedIn.ofLine hF.continuousOn (by simp [F,unit,left_id]) (by simp [F])
    rintro _ ⟨t,ht',rfl⟩
    obtain ⟨h₁,h₂⟩ := roots hfac hd hl (t*u)
    have hT : 0 < trace (compose (M a b (t*u)) A) := by
      rw [slope,mul_assoc]
      exact add_pos_of_pos_of_nonneg ht (mul_nonneg ht'.1 hum)
    apply turn_left h (detM_pos hd _) hT h₁ (h₂.trans hn.symm)
    · intro hg
      let B := compose (M a b (t*u)) A
      have hs : 0 < B.1.2*(-rate a b B) := rate_sign hd hg
      have he : rate a b B = (1-t)*m := by
        rw [show B = compose (M a b (t*u)) A from rfl,flow,mul_assoc,hu]
        ring
      rw [he] at hs
      have hm' : 0 < (-m)*B.1.2 :=
        pos_of_mul_pos_right (show 0 < (1-t)*((-m)*B.1.2) by nlinarith only [hs])
          (sub_nonneg.mpr ht'.2)
      exact Pair.Patch.sign_cross (k:= -m) (by rwa [mul_comm]) hm'
    · intro z
      rw [sign]
      have he : A.1.2 * -(t*u*Q a b z) = t*(A.1.2*(-u))*Q a b z := by ring
      rw [he]
      apply mul_nonneg (mul_nonneg ht'.1 hua.le)
      by_cases hz : z=0
      · simp [Q,hz]
      · exact (Q_pos hd hz).le
  refine ⟨_,hj.target_mem.2.1.node ?_,hj⟩
  rw [jac_left]
  intro hg
  have he := rate_sign hd hg
  rw [flow,hu,sub_self,neg_zero,mul_zero] at he
  exact he.false

end Chambers.Node.Elliptic
