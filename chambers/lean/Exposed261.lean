import NodalRegular261

/-! A recurrent saddle network of a regular quadratic field has a
finite focus for which every line through the focus meets the network.
Equator points count as intersections with the corresponding line. -/
open Set Filter
noncomputable section
namespace Chambers.Network
open Chambers.Affine
variable {f : Coeff} (N : Network f)

def Uncut (p : Plane) : Prop := ∀ v : Plane, ¬N.Sided (line p v)

theorem low_sided (H : N.Interior) (p v : Plane) :
    N.Sided (line p v) ↔ N.Sided (fun q => wedge v (affine q-p)) := by
  constructor
  · rintro (h|h)
    · left
      intro q hq
      have hh := h q hq
      rw [finite_line p v (H q hq).ne'] at hh
      exact (mul_pos_iff_of_pos_left (H q hq)).mp hh
    right
    intro q hq
    have hh := h q hq
    rw [finite_line p v (H q hq).ne'] at hh
    exact neg_of_mul_neg_right hh (H q hq).le
  rintro (h|h)
  · left
    intro q hq
    rw [finite_line p v (H q hq).ne']
    exact mul_pos (H q hq) (h q hq)
  right
  intro q hq
  rw [finite_line p v (H q hq).ne']
  exact mul_neg_of_pos_of_neg (H q hq) (h q hq)

theorem uncut_iff (p : Plane) :
    N.Uncut p ↔ ∀ v, ∃ q ∈ N.support, line p v q = 0 := by
  constructor
  · intro h v
    by_contra! he
    exact h v (N.strict_cut p v (fun q hq hl => (he _ hq hl).elim))
  intro h v he
  obtain ⟨q,hq,hh⟩ := h v
  exact he.ne hq hh

include N in
theorem cyclic : circuit f := by
  obtain ⟨p,hp⟩ := N.inhabit
  refine ⟨p,?_⟩
  have ht {q} (he : Relation.TransGen (graphOn f N.knots) p q) :
      Relation.TransGen (edge f) p q := by
    induction he with
    | single e => exact .single e.2.2
    | tail _ e ih => exact ih.tail e.2.2
  exact ht (N.go _ hp _ hp)

include N in
theorem nonsaddle (hi : ¬badInfinity f) (hs : SimpleZeros f) :
    ∃ p, vel f p = 0 ∧ 0 < det f p := by
  by_contra! hn
  have he : Nonfocal f := fun p hp =>
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hn p hp)).trans (sq_nonneg _)
  exact (he.clear hi hs).acyclic hi N.cyclic

theorem uncut_mark (hi : ¬badInfinity f) (hs : SimpleZeros f) :
    ∃ p, vel f p = 0 ∧ 0 < det f p ∧ N.Uncut p := by
  by_contra! hc
  have he (p : Plane) (hp : vel f p = 0) (hd : 0 ≤ det f p) :
      ∃ v, N.Sided (line p v) := by
    have ht := hc p hp (lt_of_le_of_ne hd (hs p hp).symm)
    unfold Uncut at ht
    push Not at ht
    exact ht
  by_cases hl : leadingTag f = 2
  · obtain ⟨p,hp,hd,ha⟩ := Axes.choose ((infinity_regular_iff _).mp hi).1 hs hl
    obtain ⟨g,G,h⟩ := N.screen_of_sided hp hd ha he
    exact h.impossible
  have ht := N.interior hi hl
  obtain ⟨p,hp,hd⟩ := N.nonsaddle hi hs
  have hcut : N.Cuts f affine := by
    intro q hq hn
    obtain ⟨v,hv⟩ := he q hq hn
    exact ⟨v,(N.low_sided ht q v).mp hv⟩
  exact hcut.impossible (N.chart ht) hp hd

theorem uncut_not_permitted (hi : ¬badInfinity f) (hs : SimpleZeros f)
    {p : Plane} (hp : vel f p = 0) (hd : 0 < det f p) (ht : tr f p ≠ 0)
    (h : N.Uncut p) : ¬Collar.Permitted f p := by
  intro hu
  by_cases hl : leadingTag f = 2
  · have he := Axes.sparse ((infinity_regular_iff _).mp hi).1 hs hl
    obtain ⟨v,hv⟩ := Axes.local_cut N he hp hd ht hu
    exact h _ hv
  have hN := N.interior hi hl
  rcases hu.dichotomy hd ht with ⟨v,hv,hr,hj⟩|⟨v,hv⟩
  · apply h v
    apply (N.low_sided hN p v).mpr
    apply (N.chart hN).invariant_line hp hd hv
    intro t
    rw [Collar.sweep hp,hr,hj,mul_zero,mul_zero,add_zero]
  exact h v (N.strong_cut hp hd hv)

theorem uncut_focus (hi : ¬badInfinity f) (hs : SimpleZeros f)
    {p : Plane} (hp : vel f p = 0) (hd : 0 < det f p) (h : N.Uncut p) :
    tr f p^2 < 4*det f p := by
  by_contra! he
  have ht : tr f p ≠ 0 := by intro hh; rw [hh] at he; linarith only [hd,he]
  apply N.uncut_not_permitted hi hs hp hd ht h
  rcases he.lt_or_eq with he|he
  · exact .inl he
  exact .inr (Collar.repeated hi hd he)

theorem exposed_focus (hi : ¬badInfinity f) (hs : SimpleZeros f) :
    ∃ p, vel f p = 0 ∧ tr f p^2 < 4*det f p ∧ ∀ v, ∃ q ∈ N.support, line p v q = 0 := by
  obtain ⟨p,hp,hd,he⟩ := N.uncut_mark hi hs
  exact ⟨p,hp,N.uncut_focus hi hs hp hd he,(N.uncut_iff _).mp he⟩

end Chambers.Network