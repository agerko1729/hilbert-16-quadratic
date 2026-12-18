import LineTracks261

/-! At equal height and equal force the two residues have
the sign of q. This determines the order of the slopes
and controls both residues beyond the contact. -/
open Set Function
noncomputable section
namespace Chambers.Line
open FourCycles (DoubleParams)
variable {p : DoubleParams} {l r s t : ℝ}

def B (p : DoubleParams) (x : ℝ) := E p/J p + 1/(x-1)

theorem P_decr (hq : 0 < p.q) : StrictAntiOn (P p) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
    (fun y hy => (Pd p hy).continuousAt.continuousWithinAt)
  rw [interior_Ioi]
  intro y hy
  rw [(Pd p hy).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hq) (Ppos _ hy)) hy

theorem P_incr (hq : p.q < 0) : StrictMonoOn (P p) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun y hy => (Pd p hy).continuousAt.continuousWithinAt)
  rw [interior_Ioi]
  intro y hy
  rw [(Pd p hy).deriv]
  exact div_pos (mul_pos (neg_pos.mpr hq) (Ppos _ hy)) hy

theorem BA (hj : J p ≠ 0) (x : ℝ) : A p x = J p*B p x := by
  unfold A B
  rw [mul_add,mul_div_cancel₀ _ hj]
  ring

structure Contact (p : DoubleParams) (l r : ℝ) : Prop where
  lp : 0 < l
  lt : l < 1
  rt : 1 < r
  level : p.F l = p.F r
  value : p.D l = p.D r

theorem Contact.equal (c : Contact p l r) (h : Shape p) (hj : J p ≠ 0) :
    P p l * B p l = P p r * B p r := by
  have hh := congrArg Neg.neg c.value
  rw [h.profile c.lp c.lt.ne,h.profile (zero_lt_one.trans c.rt) c.rt.ne',c.level,BA hj,BA hj] at hh
  apply mul_left_cancel₀ hj
  linarith

theorem B_order (h₁ : l < 1) (h₂ : 1 < r) : B p l < E p / J p ∧ E p / J p < B p r := by
  have hm := one_div_neg.mpr (sub_neg.mpr h₁)
  have hr := one_div_pos.mpr (sub_pos.mpr h₂)
  unfold B; constructor <;> linarith

theorem Contact.pos (c : Contact p l r) (h : Shape p) (hj : J p ≠ 0) (hq : 0 < p.q) :
    0 < B p l ∧ 1 < E p / J p := by
  have hp := P_decr hq c.lp (zero_lt_one.trans c.rt) (c.lt.trans c.rt)
  obtain ⟨h₁,h₂⟩ := B_order (p:=p) c.lt c.rt
  have he := c.equal h hj
  have ht : 0 < (P p l - P p r) * B p l := by
    linarith only [he,mul_pos (Ppos p (zero_lt_one.trans c.rt)) (sub_pos.mpr (h₁.trans h₂))]
  have hs := pos_of_mul_pos_right ht (sub_nonneg.mpr hp.le)
  refine ⟨hs,?_⟩
  have ha : 1/(l-1) < -1 := (div_lt_iff_of_neg (sub_neg.mpr c.lt)).mpr (by linarith [c.lp])
  unfold B at hs; linarith

theorem Contact.neg (c : Contact p l r) (h : Shape p) (hj : J p ≠ 0) (hq : p.q < 0) :
    B p r < 0 ∧ E p / J p < 0 := by
  have hp := P_incr hq c.lp (zero_lt_one.trans c.rt) (c.lt.trans c.rt)
  obtain ⟨h₁,h₂⟩ := B_order (p:=p) c.lt c.rt
  have he := c.equal h hj
  have ht : (P p r - P p l) * B p r < 0 := by
    linarith only [he,mul_pos (Ppos p c.lp) (sub_pos.mpr (h₁.trans h₂))]
  have hs := neg_of_mul_neg_right ht (sub_nonneg.mpr hp.le)
  exact ⟨hs,h₂.trans hs⟩

theorem B_anti (p : DoubleParams) (hst : s ≤ t) (hh : 0 < (t-1)*(s-1)) : B p t ≤ B p s := by
  have h₁ := right_ne_zero_of_mul hh.ne'
  have h₂ := left_ne_zero_of_mul hh.ne'
  have he : B p s - B p t = (t-s)/((t-1)*(s-1)) := by
    unfold B; field_simp; ring
  exact sub_nonneg.mp (he.symm ▸ div_nonneg (sub_nonneg.mpr hst) hh.le)

theorem Contact.tail (c : Contact p l r) (h : Shape p) (hj : J p ≠ 0)
    (ht : t ≤ l ∨ r ≤ t) : 0 < p.q * B p t := by
  rcases lt_or_gt_of_ne h.q with hn|hp
  · obtain ⟨h₁,h₂⟩ := c.neg h hj hn
    apply mul_pos_of_neg_of_neg hn
    rcases ht with ht|ht
    · exact (B_order (ht.trans_lt c.lt) c.rt).1.trans h₂
    exact (B_anti p ht (mul_pos (sub_pos.mpr (c.rt.trans_le ht)) (sub_pos.mpr c.rt))).trans_lt h₁
  obtain ⟨h₁,h₂⟩ := c.pos h hj hp
  apply mul_pos hp
  rcases ht with ht|ht
  · exact h₁.trans_le (B_anti p ht (mul_pos_of_neg_of_neg (sub_neg.mpr c.lt) (sub_neg.mpr (ht.trans_lt c.lt))))
  exact (zero_lt_one.trans h₂).trans (B_order c.lt (c.rt.trans_le ht)).2

theorem Contact.slopes (c : Contact p l r) (h : Shape p) (hj : J p ≠ 0)
    (ht : t ≤ l ∨ r ≤ t) (hp : 0 < t) :
    (0 < J p/(t-1) → slope p t < G p) ∧ (J p/(t-1)<0 → G p < slope p t) := by
  have hn : t ≠ 1 := ht.elim (fun he => (he.trans_lt c.lt).ne) (fun he => (c.rt.trans_le he).ne')
  have hh : 0 < p.q*B p t+t/(t-1)^2 :=
    add_pos (c.tail h hj ht) (div_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)))
  have he : G p-slope p t = J p/(t-1) * (p.q*B p t+t/(t-1)^2) := by
    unfold slope; rw [BA hj]; field_simp; ring
  exact ⟨fun hu => sub_pos.mp (he.symm ▸ mul_pos hu hh),
    fun hu => sub_neg.mp (he.symm ▸ mul_neg_of_neg_of_pos hu hh)⟩

end Chambers.Line
