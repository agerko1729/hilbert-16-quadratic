import TieContact261
open Set
noncomputable section
namespace Chambers.Tie
open FourCycles (DoubleParams)
open FourCycles.DoubleParams (Graph)
open Chambers.Line (Contact)
open Chambers.Offset (slope)
variable {p : DoubleParams} {t l r m : ℝ}

theorem slopes (c : Contact p l r) (h : Shape p) (hj : J p ≠ 0)
    (ht : t ≤ l ∨ r ≤ t) (hp : 0 < t) :
    (0 < J p/(t-1) → slope p t < p.γ) ∧ (J p/(t-1)<0 → p.γ < slope p t) := by
  have hn : t ≠ 1 := ht.elim (fun he => (he.trans_lt c.lt).ne) (fun he => (c.rt.trans_le he).ne')
  have hm := sub_pos.mpr (h.toShape.away hp)
  have hk : 0 < p.k := by unfold DoubleParams.k; linarith [h.neg]
  have he : J p = p.U*(1-p.K) := by
    have ha : p.K-1 ≠ 0 := by linarith [h.opp.1]
    unfold J DoubleParams.U; field_simp; ring
  have hb : p.b p.K t < 0 := div_neg_of_neg_of_pos
    (add_neg (mul_neg_of_neg_of_pos h.neg hp) (mul_neg_of_pos_of_neg hk h.opp.1)) (sq_pos_of_pos hm)
  let S := B p t * p.b p.K t + t/((t-p.K)*(t-1)^2)
  have hv : 0 < S := add_pos (mul_pos_of_neg_of_neg (tail c h hj ht) hb)
    (div_pos hp (mul_pos hm (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))))
  have hh : p.B t = J p * S := by
    rw [DoubleParams.B,h.zero,zero_add]
    unfold S B DoubleParams.b E DoubleParams.k
    field_simp
    rw [he]
    ring
  have hg : p.γ - slope p t = J p/(t-1) * (t^2*S/(t-p.K)) := by
    unfold Offset.slope DoubleParams.slope DoubleParams.A
    rw [hh]; field_simp; ring
  have ht' : 0 < t^2*S/(t-p.K) := by positivity
  exact ⟨fun hu => sub_pos.mp (hg.symm ▸ mul_pos hu ht'),
    fun hu => sub_neg.mp (hg.symm ▸ mul_neg_of_neg_of_pos hu ht')⟩

theorem Shape.Jsign (h : Shape p) (g : Graph p m) :
    (m < 1 → 0 < J p) ∧ (1 < m → J p < 0) := by
  obtain ⟨ha,hb⟩ := h.toShape.cross g
  exact ⟨fun ht => neg_pos.mpr (g.above _ ⟨ht,hb.le⟩),
    fun ht => neg_neg_of_pos (g.below _ ⟨ha.le,ht⟩)⟩

theorem Shape.repels (h : Shape p) (g : Graph p m) (hm : 1 < m) :
    0 < g.exponent := by
  obtain ⟨u⟩ := h.toShape.wings g
  have hj := (h.Jsign g).2 hm
  have hj' := hj.ne
  have hh (t) (ht : t ∈ Ioo 0 (min u.L.h u.R.h)) (he : u.L.Q t = u.R.Q t) :
      slope p (u.L.u t) < slope p (u.R.u t) ∧
        ∀ s ∈ Ioo t u.L.h, slope p (u.L.u s) < p.γ := by
    have c := u.contact ht he
    have hl := slopes c h hj' (t:=u.L.u t) (.inl le_rfl) c.lp
    have hq := slopes c h hj' (t:=u.R.u t) (.inr le_rfl) (zero_lt_one.trans c.rt)
    have h₁ := hl.1 (div_pos_of_neg_of_neg hj (sub_neg.mpr c.lt))
    have h₂ := hq.2 (div_neg_of_neg_of_pos hj (sub_pos.mpr c.rt))
    refine ⟨h₁.trans h₂,?_⟩
    intro s hs
    have hs' : s ∈ Ioo 0 u.L.h := ⟨ht.1.trans hs.1,hs.2⟩
    have h₃ := Offset.decr u h.toShape ⟨ht.1.le,(ht.2.trans_le (min_le_left _ _)).le⟩
      (Ioo_subset_Icc_self hs') hs.1
    exact (slopes c h hj' (.inl h₃.le) (g.lp.trans (u.L.interior hs').1)).1
      (div_pos_of_neg_of_neg hj (sub_neg.mpr (u.L.in_pair hs').2))
  have hv := Offset.duration h.toShape u.L u.R (by rw [u.left,g.ul]) (by rw [u.left,g.dl])
    (fun t ht he => (hh t ht he).1) (.inl (fun t ht he s hs => ((hh t ht he).2 s hs).trans (p.gamma_lt_offset h.opp)))
  rw [u.left,u.right] at hv
  exact sub_pos.mpr hv

theorem Shape.attracts (h : Shape p) (g : Graph p m) (hm : m < 1) :
    g.exponent < 0 := by
  obtain ⟨u⟩ := h.toShape.wings g
  have hj := (h.Jsign g).1 hm
  have hj' := hj.ne'
  have hh (t) (ht : t ∈ Ioo 0 (min u.R.h u.L.h)) (he : u.R.Q t = u.L.Q t) :
      slope p (u.R.u t) < slope p (u.L.u t) ∧
        ∀ s ∈ Ioo t u.R.h, slope p (u.R.u s) < p.γ := by
    have c := u.contact (by rwa [min_comm]) he.symm
    have hl := slopes c h hj' (t:=u.L.u t) (.inl le_rfl) c.lp
    have hq := slopes c h hj' (t:=u.R.u t) (.inr le_rfl) (zero_lt_one.trans c.rt)
    have h₁ := hl.2 (div_neg_of_pos_of_neg hj (sub_neg.mpr c.lt))
    have h₂ := hq.1 (div_pos hj (sub_pos.mpr c.rt))
    refine ⟨h₂.trans h₁,?_⟩
    intro s hs
    have hs' : s ∈ Ioo 0 u.R.h := ⟨ht.1.trans hs.1,hs.2⟩
    have h₃ := Offset.incr u h.toShape ⟨ht.1.le,(ht.2.trans_le (min_le_left _ _)).le⟩
      (Ioo_subset_Icc_self hs') hs.1
    exact (slopes c h hj' (.inr h₃.le) (g.lp.trans (u.R.interior hs').1)).1
      (div_pos hj (sub_pos.mpr (u.R.in_pair hs').1))
  have hv := Offset.duration h.toShape u.R u.L (by rw [u.right,g.uh]) (by rw [u.right,g.dh])
    (fun t ht he => (hh t ht he).1) (.inl (fun t ht he s hs => ((hh t ht he).2 s hs).trans (p.gamma_lt_offset h.opp)))
  rw [u.left,u.right] at hv
  exact sub_neg.mpr hv

end Chambers.Tie
