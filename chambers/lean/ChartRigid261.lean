import ChartRect261

/-! Rigidity of rectangular coordinates. The abscissa is intrinsic
and the ordinate is defined only up to a positive constant. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Chart
open Chambers.Affine
variable {f g : Coeff} {M : Matrix2} {u : Plane}

theorem Form.result (h : Form f) : leadResultant f = f 3*f 5 := by
  simp [leadResultant,Binary.resultant,h.1.2.2.1,h.1.2.2.2.1,h.1.2.2.2.2]

theorem Form.tags (h : Form f) :
    (0 < f 3 ∧ f 3 < 1 ∧ 0 < f 5 ∧ leadingTag f = 0) ∨
      (1 < f 3 ∧ f 5 < 0 ∧ leadingTag f = 2) := by
  rcases h.2 with ⟨ha,hb,hc⟩|⟨ha,hb⟩
  · left; refine ⟨ha,hb,hc,?_⟩
    change (if leadResultant f < 0 then _ else _) = _
    rw [h.result,ite_eq_right (mul_pos ha hc).not_gt]
  right; refine ⟨ha,hb,?_⟩
  rw [leadingTag,Binary.positiveClass_iff]
  refine ⟨?_,?_⟩
  · change leadResultant f < 0
    rw [h.result]; exact mul_neg_of_pos_of_neg (zero_lt_one.trans ha) hb
  simp [Binary.orient,h.1.2.2.1,h.1.2.2.2.1,h.1.2.2.2.2]; linarith

theorem Form.infty (h : Form f) : ¬badInfinity f ∧ angularTag f = 3 := by
  have hr : leadResultant f ≠ 0 := by
    rw [h.result]; rcases h.2 with h|h
    · exact (mul_pos h.1 h.2.2).ne'
    exact (mul_neg_of_pos_of_neg (zero_lt_one.trans h.1) h.2).ne
  have hd : 0 < (1-f 3)*f 5 := by
    rcases h.2 with h|h
    · exact mul_pos (sub_pos.mpr h.2.1) h.2.2
    exact mul_pos_of_neg_of_neg (sub_neg.mpr h.1) h.2
  have hp : 0 < delta f := by
    rw [horizontal_delta h.1.2.2.1]
    simp only [disc,kappa,h.1.2.2.2.1]
    exact mul_pos (sq_pos_of_ne_zero (left_ne_zero_of_mul hd.ne'))
      (by linarith only [hd,sq_nonneg (beta f)])
  refine ⟨infinity_regular ((leading_polynomial _).2 (.inl hr)) hp.ne',?_⟩
  change (if 0 < delta f then 3 else 1) = (3:ℕ)
  rw [ite_eq_left hp]

theorem Rect.trace (h : Rect f) (p : Plane) :
    tr f p = (2*f 3+1)*p.1 + f 4*p.2 + f 1 := by
  simp [tr,h.2.1,h.2.2.2.1,h.2.2.2.2]; ring

theorem horizontal (hf : Form f) (hg : Form g) (hp : Pushes M u f g)
    (ht : leadingTag f = leadingTag g) : M.1.2 = 0 := by
  by_contra hn
  have he := hp.boundary (1,0)
  have ha := congrArg Prod.fst he
  have hb := congrArg Prod.snd he
  simp [act,hom,hf.1.2.2.1,hg.1.2.2.1,hg.1.2.2.2.1,hg.1.2.2.2.2] at ha hb
  have he' : M.1.1 = f 3 := by apply mul_left_cancel₀ hn; linear_combination hb
  have hc := (hp.eigenvalues (1,0)).1
  have hd := (hp.eigenvalues (0,0)).1
  simp [hf.1.trace,hg.1.trace,act] at hc hd
  rw [he'] at ha hc
  have hh : f 3 * (1 - g 3*f 3) + g 5 * M.1.2^2 = 0 := by
    linear_combination ha - f 3 * (hc-hd)
  rcases hf.tags with hf|hf <;> rcases hg.tags with hg|hg
  · have ht := mul_lt_mul_of_pos_left hf.2.1 hg.1
    have he : 0 < 1 - g 3*f 3 := by linarith only [ht,hg.2.1]
    exact (add_pos (mul_pos hf.1 he) (mul_pos hg.2.2.1 (sq_pos_of_ne_zero hn))).ne' hh
  · omega
  · omega
  have ht := mul_lt_mul_of_pos_left hf.1 (zero_lt_one.trans hg.1)
  have he : 1 - g 3*f 3 < 0 := by linarith only [ht,hg.1]
  exact (add_neg (mul_neg_of_pos_of_neg (zero_lt_one.trans hf.1) he)
    (mul_neg_of_neg_of_pos hg.2.1 (sq_pos_of_ne_zero hn))).ne hh

def scale (s : ℝ) : Matrix2 := ((1,0),(0,s))

theorem scale_act (s : ℝ) (p : Plane) : act (scale s) p = (p.1,s*p.2) := by simp [act,scale]

theorem rigid (hf : Form f) (hg : Form g) (hp : Pushes M u f g)
    (ht : leadingTag f = leadingTag g) (hm : 0 < determinant M) :
    ∃ s : ℝ, 0 < s ∧ M = scale s ∧ u = 0 ∧ g 6 = s*f 6 := by
  have he := horizontal hf hg hp ht
  obtain ⟨⟨a,c⟩,⟨b,d⟩⟩ := M
  change c = 0 at he; subst c
  have hd : 0 < a*d := by simpa [determinant,wedge] using hm
  have hy := right_ne_zero_of_mul hd.ne'
  have hz (x y : ℝ) := congrArg Prod.snd (hp.forward (x,y))
  simp [act,hg.1.transverse,hf.1.transverse] at hz
  have ha : a = 1 := by
    apply mul_right_cancel₀ hy
    linear_combination hz 1 1 - hz 1 0 - hz 0 1 + hz 0 0
  have hb : b = 0 := by
    apply mul_right_cancel₀ hy
    linear_combination (hz 0 1 + hz 0 (-1))/2 - hz 0 0
  subst a; subst b
  have hu : u = 0 := by
    apply Prod.ext
    · change u.1 = 0
      apply mul_right_cancel₀ hy
      linear_combination hz 0 1 - hz 0 0
    change u.2 = 0
    linear_combination hz 1 0 - hz 0 0
  exact ⟨d,by simpa using hd,rfl,hu,by simpa [hu] using hz 0 0⟩

end Chambers.Chart
