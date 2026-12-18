import TrioAim261

/-! An alignment, or a pair of secants straddling the real
angular direction. In the latter case the sink is a node. -/
open Set
noncomputable section
namespace Chambers.AlignTrio
open Chambers.Affine Wheel
variable {a b : ℝ} {p q r : Plane} {f g : Coeff}

def Reached (f : Coeff) :=
  ∃ g p q, JoinedIn U f g ∧ Correct g p q ∧ ang g (q-p) = 0

theorem Reached.transport (h : Reached g) (hj : JoinedIn U f g) : Reached f := by
  obtain ⟨k,p,q,hh,hs,ha⟩ := h
  exact ⟨k,p,q,hj.trans hh,hs,ha⟩

theorem delta_neg (hi : ¬badInfinity f) (ha : angularTag f = 1) : delta f < 0 := by
  have hd := ((infinity_regular_iff _).mp hi).2
  change (if 0 < delta f then 3 else 1) = (1:ℕ) at ha
  split at ha
  · omega
  exact lt_of_le_of_ne (le_of_not_gt (by assumption)) hd

theorem together (hf : f ∈ U) (ho : NoOrbit f) (ht : angularTag f = 1)
    (hp : Correct f p r) (hq : Correct f q r)
    (hmarks : ∀ v ∈ Chart.marks f, v = p ∨ v = q ∨ v = r)
    (ha : 0 ≤ ang f (r-p)*ang f (r-q)) : Reached f := by
  rcases ha.eq_or_lt with ha|ha
  · rcases mul_eq_zero.mp ha.symm with hh|hh
    · exact ⟨f,p,r,JoinedIn.refl hf,hp,hh⟩
    exact ⟨f,q,r,JoinedIn.refl hf,hq,hh⟩
  obtain ⟨a,b,hb,hF⟩ := Node.has_Q (delta_neg (fun he => no_event hf (.inr (.inl he))) ht)
  let d := -ang f (r-p)
  have hs : d*ang f (r-p) < 0 := by
    unfold d; rw [neg_mul]; exact neg_neg_of_pos (mul_self_pos.mpr (left_ne_zero_of_mul ha.ne'))
  have hs' : d*ang f (r-q) < 0 := by unfold d; rw [neg_mul]; exact neg_neg_of_pos ha
  obtain ⟨x,hx,hx'⟩ := mark hp hb hs
  obtain ⟨y,hy,hy'⟩ := mark hq hb hs'
  have hu : Aim f a b x d p r := ⟨hp,hs,hx,hx'⟩
  have hv : Aim f a b y d q r := ⟨hq,hs',hy,hy'⟩
  have hj : JoinedIn U f (turn f a b (max x y) d) := by
    refine move hf ho ht hF hb (left_ne_zero_of_mul hs.ne) ?_
    intro v hm
    rcases hmarks _ hm with he|he|he
    · exact ⟨x,le_max_left _ _,p,r,hu,.inl he⟩
    · exact ⟨y,le_max_right _ _,q,r,hv,.inl he⟩
    exact ⟨x,le_max_left _ _,p,r,hu,.inr he⟩
  rcases le_total y x with h|h
  · rw [max_eq_left h] at hj; exact ⟨_,_,_,hj,hx,hx'⟩
  rw [max_eq_right h] at hj; exact ⟨_,_,_,hj,hy,hy'⟩

theorem between (hr : r ∈ zeros f) (hp : p ∈ zeros f) (hq : q ∈ zeros f)
    (hne : r ≠ p) (hne' : r ≠ q) (ha : ang f (r-p)*ang f (r-q) ≤ 0) :
    4*det f r ≤ tr f r^2 := by
  by_contra! hd
  have h : Node.Focus (jac f r) := by rw [Node.Focus,trace_jac,determinant_jac]; exact hd
  have he (p : Plane) (hp : p ∈ zeros f) (hn : r ≠ p) :
      0 < (jac f r).1.2*ang f (r-p) := by
    have ht := h.sign (sub_ne_zero.mpr hn)
    rw [(Chart.secant hp hr).2] at ht
    exact ht
  have ht := mul_pos (he _ hp hne) (he _ hq hne')
  have hu := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (jac f r).1.2) ha
  linarith only [ht,hu]

end Chambers.AlignTrio
