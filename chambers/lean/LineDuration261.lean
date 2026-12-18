import LineRatio261

/-! The normalized exponent has the opposite sign to the
marked trace 1-m. -/
open Set Function
noncomputable section
namespace Chambers.Line
open FourCycles (DoubleParams)
open FourCycles.DoubleParams (Graph)
variable {p : DoubleParams} {m c d x y : ℝ} {g : Graph p m}

theorem Q_eq (v : Flight g c d) (t : ℝ) : v.Q t = -p.D (v.u t) := neg_one_mul _

theorem level (v : Flight g c d) {t : ℝ} (ht : t ∈ Ioo 0 v.h) : p.F (v.u t) = t + p.F 1 := by
  linarith only [v.height t (Ioo_subset_Icc_self ht)]

theorem bound (h : Shape p) (hr : p.R m = 0) (v : Flight g c d) (w : Flight g x y)
    (ha : ∀ s ∈ Ioo 0 v.h, ∀ t ∈ Ioo 0 v.h, s ≤ t → away m (v.u s) (v.u t))
    (hs : ∀ t ∈ Ioo 0 (min v.h w.h), v.Q t = w.Q t →
      ∀ s ∈ Ioo t v.h, slope p (v.u s) < G p) : Bound v w := by
  rcases le_or_gt (G p) 0 with hl|hl
  · exact .inl fun t ht he s hs' => (hs t ht he s hs').trans_le (hl.trans (by norm_num))
  have hh : Outer g := ⟨h,hr,hl⟩
  right
  refine ⟨fun t ht => ?_,fun s hs t ht he => ?_⟩
  · rw [Q_eq]; exact hh.force_pos (ha _ ht _ ht le_rfl) (v.interior ht)
  dsimp only
  rw [Q_eq,Q_eq]
  exact hh.quotient (ha _ hs _ ht he) (v.interior hs) (v.interior ht) hs.1 he (level v hs) (level v ht)

theorem Shape.repels (h : Shape p) (g : Graph p m) (hr : p.R m = 0) (hm : 1 < m) :
    0 < g.exponent := by
  obtain ⟨u⟩ := h.wings g
  have hj := (h.Jsign g).2 hm
  have hj' := hj.ne
  have ha (s) (hs : s ∈ Ioo 0 u.L.h) (t) (ht : t ∈ Ioo 0 u.L.h) (he : s ≤ t) :
      away m (u.L.u s) (u.L.u t) :=
    .inr ⟨hm,(u.L.in_pair hs).2,
      (u.decr h).antitoneOn (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht) he⟩
  have hh (t) (ht : t ∈ Ioo 0 (min u.L.h u.R.h)) (he : u.L.Q t = u.R.Q t) :
      slope p (u.L.u t) < slope p (u.R.u t) ∧
        ∀ s ∈ Ioo t u.L.h, slope p (u.L.u s) < G p := by
    have c := u.contact ht he
    have hl := c.slopes h hj' (t:=u.L.u t) (.inl le_rfl) c.lp
    have hq := c.slopes h hj' (t:=u.R.u t) (.inr le_rfl) (zero_lt_one.trans c.rt)
    have h₁ := hl.1 (div_pos_of_neg_of_neg hj (sub_neg.mpr c.lt))
    have h₂ := hq.2 (div_neg_of_neg_of_pos hj (sub_pos.mpr c.rt))
    refine ⟨h₁.trans h₂,?_⟩
    intro s hs
    have hs' : s ∈ Ioo 0 u.L.h := ⟨ht.1.trans hs.1,hs.2⟩
    have h₃ := u.decr h ⟨ht.1.le,(ht.2.trans_le (min_le_left _ _)).le⟩
      (Ioo_subset_Icc_self hs') hs.1
    exact (c.slopes h hj' (.inl h₃.le) (g.lp.trans (u.L.interior hs').1)).1
      (div_pos_of_neg_of_neg hj (sub_neg.mpr (u.L.in_pair hs').2))
  have hv := duration h u.L u.R (by rw [u.left,g.ul]) (by rw [u.left,g.dl])
    (fun t ht he => (hh t ht he).1) (bound h hr u.L u.R ha (fun t ht he => (hh t ht he).2))
  rw [u.left,u.right] at hv
  exact sub_pos.mpr hv

theorem Shape.attracts (h : Shape p) (g : Graph p m) (hr : p.R m = 0) (hm : m < 1) :
    g.exponent < 0 := by
  obtain ⟨u⟩ := h.wings g
  have hj := (h.Jsign g).1 hm
  have hj' := hj.ne'
  have ha (s) (hs : s ∈ Ioo 0 u.R.h) (t) (ht : t ∈ Ioo 0 u.R.h) (he : s ≤ t) :
      away m (u.R.u s) (u.R.u t) :=
    .inl ⟨hm,(u.R.in_pair hs).1,
      (u.incr h).monotoneOn (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht) he⟩
  have hh (t) (ht : t ∈ Ioo 0 (min u.R.h u.L.h)) (he : u.R.Q t = u.L.Q t) :
      slope p (u.R.u t) < slope p (u.L.u t) ∧
        ∀ s ∈ Ioo t u.R.h, slope p (u.R.u s) < G p := by
    have c := u.contact (by rwa [min_comm]) he.symm
    have hl := c.slopes h hj' (t:=u.L.u t) (.inl le_rfl) c.lp
    have hq := c.slopes h hj' (t:=u.R.u t) (.inr le_rfl) (zero_lt_one.trans c.rt)
    have h₁ := hl.2 (div_neg_of_pos_of_neg hj (sub_neg.mpr c.lt))
    have h₂ := hq.1 (div_pos hj (sub_pos.mpr c.rt))
    refine ⟨h₂.trans h₁,?_⟩
    intro s hs
    have hs' : s ∈ Ioo 0 u.R.h := ⟨ht.1.trans hs.1,hs.2⟩
    have h₃ := u.incr h ⟨ht.1.le,(ht.2.trans_le (min_le_left _ _)).le⟩
      (Ioo_subset_Icc_self hs') hs.1
    exact (c.slopes h hj' (.inr h₃.le) (g.lp.trans (u.R.interior hs').1)).1
      (div_pos hj (sub_pos.mpr (u.R.in_pair hs').1))
  have hv := duration h u.R u.L (by rw [u.right,g.uh]) (by rw [u.right,g.dh])
    (fun t ht he => (hh t ht he).1) (bound h hr u.R u.L ha (fun t ht he => (hh t ht he).2))
  rw [u.left,u.right] at hv
  exact sub_neg.mpr hv

end Chambers.Line
