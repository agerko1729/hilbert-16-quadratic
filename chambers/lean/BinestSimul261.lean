import BinestThree261

/-! Parameters for simultaneous weak trace. The second
ordinary abscissa is determined by the common rise. -/
open Set
noncomputable section
namespace Chambers.Binest.Simul
open Data
def den (q r : ℝ) := 1+q*(1-r)
def B (q a r s : ℝ) := a*den q r/den q s
def make (q a r s : ℝ) : Data := ⟨q,a,a*r,B q a r s,B q a r s*s⟩
def pair (q a r s : ℝ) : S := let w := make q a r s; (w,w.right)
def bound (q : ℝ) := (1+2*q)^2/(4*q*(q-1))
def thin (r : ℝ) := 0 < r ∧ r < 1
def options (q r s : ℝ) :=
  (0 < q ∧ q<1 ∧ thin r ∧ thin s) ∨ (q<0 ∧ 1<r ∧ 1<s ∧ bound q<r*s)
structure Good (q a r s : ℝ) : Prop where
  pos : 0<a
  shape : options q r s
  ne : 1+2*q ≠ 0

variable {q a r s : ℝ}
theorem factor (h : q < 0) : 0 < 4*q*(q-1) := by
  exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
theorem Good.ratio (h : Good q a r s) : 0 < r ∧ 0 < s ∧ 0 < q*(1-r) ∧ 0 < q*(1-s) := by
  rcases h.shape with ⟨h,_,hr,hs⟩|⟨h,hr,hs,_⟩
  · exact ⟨hr.1,hs.1,mul_pos h (sub_pos.mpr hr.2),mul_pos h (sub_pos.mpr hs.2)⟩
  exact ⟨zero_lt_one.trans hr,zero_lt_one.trans hs,mul_pos_of_neg_of_neg h (sub_neg.mpr hr),
    mul_pos_of_neg_of_neg h (sub_neg.mpr hs)⟩
theorem Good.d (h : Good q a r s) : 0 < den q s := add_pos zero_lt_one h.ratio.2.2.2
theorem Good.b (h : Good q a r s) : 0 < B q a r s :=
  div_pos (mul_pos h.pos (add_pos zero_lt_one h.ratio.2.2.1)) h.d
theorem Good.roots (h : Good q a r s) : (make q a r s).Roots := by
  obtain ⟨hr,hs,hu,hv⟩ := h.ratio
  refine ⟨h.pos,h.b,mul_pos h.pos hr,mul_pos h.b hs,?_,?_⟩
  · change 0 < q*(a-a*r);linarith only [mul_pos h.pos hu]
  change 0 < q*(B q a r s-B q a r s*s);linarith only [mul_pos h.b hv]

theorem Good.equal (h : Good q a r s) : (make q a r s).rise=(make q a r s).fall := by
  have he : B q a r s*den q s=a*den q r := div_mul_cancel₀ _ h.d.ne'
  unfold rise fall make;dsimp only
  unfold den at he
  linarith only [he]

theorem Good.join (h : Good q a r s) : pair q a r s ∈ slab := by
  let w := make q a r s
  have hu := h.roots
  apply aligned (w:=w) _ h.equal
  rw [show w.right=w.half by simp [right,w,h.equal]]
  refine ⟨hu,?_,?_⟩
  · rcases h.shape with he|he
    · exact .inr ⟨he.1,he.2.1⟩
    left
    refine ⟨he.1,?_⟩
    have hv := (div_lt_iff₀ (factor he.1)).mp he.2.2.2
    have hx := mul_lt_mul_of_pos_left hv (sq_pos_of_pos (mul_pos h.pos h.b))
    unfold half P C w make;dsimp only
    linarith only [hx]
  change 0 < (1+2*q)*((1+2*q)*a*B q a r s)
  linarith only [mul_pos (mul_pos (sq_pos_of_ne_zero h.ne) h.pos) h.b]

theorem express {w : Data} (hr : w.Valid w.right) (he : w.rise=w.fall) :
    ∃ a r s, Good w.q a r s ∧ pair w.q a r s=(w,w.right) := by
  let r := w.X/w.A
  let s := w.Y/w.B
  have hu := hr.roots
  have hx : w.A*r=w.X := mul_div_cancel₀ _ hu.A.ne'
  have hy : w.B*s=w.Y := mul_div_cancel₀ _ hu.B.ne'
  have hL : 0 < w.q*(1-r) := by
    apply pos_of_mul_pos_left _ hu.A.le
    rw [mul_assoc,sub_mul,one_mul,mul_comm r,hx];exact hu.L
  have hR : 0 < w.q*(1-s) := by
    apply pos_of_mul_pos_left _ hu.B.le
    rw [mul_assoc,sub_mul,one_mul,mul_comm s,hy];exact hu.R
  have h₁ : options w.q r s := by
    rcases hr.shape with hh|hh
    swap
    · exact .inl ⟨hh.1,hh.2,⟨div_pos hu.X hu.A,sub_pos.mp (pos_of_mul_pos_right hL hh.1.le)⟩,
        ⟨div_pos hu.Y hu.B,sub_pos.mp (pos_of_mul_pos_right hR hh.1.le)⟩⟩
    refine .inr ⟨hh.1,sub_neg.mp (neg_of_mul_pos_right hL hh.1.le),sub_neg.mp (neg_of_mul_pos_right hR hh.1.le),?_⟩
    apply (div_lt_iff₀ (factor hh.1)).mpr
    apply lt_of_mul_lt_mul_left _ (sq_nonneg (w.A*w.B))
    have hz := hh.2
    rw [show w.right=w.half by simp [right,he]] at hz
    unfold half P C at hz
    rw [←hx,←hy] at hz
    linarith only [hz]
  have h₂ : Good w.q w.A r s := ⟨hu.A,h₁,left_ne_zero_of_mul hr.orient.ne'⟩
  have hb : B w.q w.A r s=w.B := by
    apply (div_eq_iff h₂.d.ne').mpr
    unfold rise fall at he
    rw [←hx,←hy] at he
    unfold den;linarith only [he]
  have hw : make w.q w.A r s=w := by simp only [make,hb,hx,hy]
  exact ⟨w.A,r,s,h₂,by simp only [pair,hw]⟩
end Chambers.Binest.Simul
