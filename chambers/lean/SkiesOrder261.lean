import SkiesReady261

/-! Distinct occupied nests must lie at the two extreme
marks. Their common trace times sense fixes the orientation
of the affine chart. -/
open Set Function
noncomputable section
namespace Chambers.Skies
open Chambers.Affine Wheel Chart
variable {f g : Coeff} {M : Matrix2} {u p q r : Plane}
def Anchor (f : Coeff) := ∃p,occupied f p ∧ handed f p<0
theorem occ_rev (h : occupied f p) : occupied (-f) p := by rwa [occupied_iff,←sizes_neg,←occupied_iff]
theorem twins_rev (h : Binest.Twins f) : Binest.Twins (-f) := by
  obtain ⟨p,q,hp,hq,hn⟩ := h
  exact ⟨p,q,occ_rev hp,occ_rev hq,hn⟩
theorem Anchor.rev (h : Anchor f) : Anchor (-f) := by
  obtain ⟨p,hp,hh⟩ := h
  exact ⟨p,occ_rev hp,(neg_handed f p).trans_lt hh⟩
theorem anchor_source {s Q} (h : f∈sourceFields s Q) : Anchor f := by
  refine ⟨0,h.2.2.2.2.1,?_⟩
  rw [handed,h.2.2.1.2]
  simpa [jac] using h.2.2.2.1.axes.2

theorem aligned (h : Pushes M u f g) (hv : occupied g (act M p+u))
    (hg : handed g (act M p+u)<0) (hf : handed f p<0) : 0<determinant M := by
  let e : Plane := (1,0)
  have hn : act M e ≠ 0 := by
    intro ha
    have he := congrArg (act (inv M)) ha
    rw [inv_act _ _ h.nonsingular,act_zero] at he
    exact one_ne_zero (congrArg Prod.fst he)
  have hr : Node.Focus (jac g (act M p+u)) := by
    rw [Node.Focus,trace_jac,determinant_jac];exact (occupied_focus hv).2
  have hc := hr.sign hn
  rw [←act_comp (jac _ _) M _,h.derivative,act_comp,act_wedge,show wedge e (act (jac f p) e)=(jac f p).1.2 by
    simp [e,wedge,act]] at hc
  have he : 0<determinant M*(handed f p*handed g (act M p+u)) := by
    have ht : tr f p ≠ 0 := left_ne_zero_of_mul hf.ne
    unfold handed;rw [(h.eigenvalues p).1]
    linarith only [mul_pos (sq_pos_of_ne_zero ht) hc]
  exact pos_of_mul_pos_left he (mul_pos_of_neg_of_neg hf hg).le

theorem Anchor.direct (hg : Anchor g) (h : Pushes M u f g)
    (hf : ∀x,occupied f x → handed f x<0) : 0<determinant M := by
  obtain ⟨y,hy,hh⟩ := hg
  obtain ⟨x,rfl⟩ := surj_frame h y
  exact aligned h hy hh (hf x (by rwa [occupied_iff,h.sizes_eq,←occupied_iff]))

end Chambers.Skies
namespace Chambers.Trine.Data.Roots
open Chambers.Affine Wheel Skies Chart
variable {w : Data} (h : w.Roots) {v : Plane}
include h

theorem extremes (ha : w.Left ∨ w.Right) (hv : occupied w.f v) : v=w.p ∨ v=w.r := by
  have ht : 0<w.phase := ha.elim (fun h' => (h.left_needs h').1) (fun h' => (h.right_needs h').1)
  exact h.focus (h.after_gate ht.le) (occupied_focus hv).1 (occupied_focus hv).2

theorem twins (hh : Binest.Twins w.f) : occupied w.f w.p ∧ occupied w.f w.r := by
  obtain ⟨x,y,hx,hy,hn⟩ := hh
  have he (v : Plane) (hv : occupied w.f v) : w.Left ∨ w.Right ∨ v=w.q := by
    rcases h.marks (occupied_focus hv).1 (by linarith only [(occupied_focus hv).2,sq_nonneg (tr w.f v)]) with ha|ha|ha
    · exact .inl (Binest.occ_present (ha ▸ hv))
    · exact .inr (.inr ha)
    exact .inr (.inl (Binest.occ_present (ha ▸ hv)))
  have ha : w.Left ∨ w.Right := by
    rcases he x hx with hl|hr|he'
    · exact .inl hl
    · exact .inr hr
    rcases he y hy with hl|hr|hh
    · exact .inl hl
    · exact .inr hr
    exact (hn (he'.trans hh.symm)).elim
  rcases h.extremes ha hx with rfl|rfl <;> rcases h.extremes ha hy with rfl|rfl
  · exact (hn rfl).elim
  · exact ⟨hx,hy⟩
  · exact ⟨hy,hx⟩
  exact (hn rfl).elim

theorem neg_west (hv : occupied w.f w.p) : tr w.f w.p<0 := by
  obtain ⟨G,hG⟩ := hv
  rw [h.west_sign];exact div_neg_of_neg_of_pos (h.west_need hG.1.1 hG.2.2).2.1 h.posA
theorem pos_east (hv : occupied w.f w.r) : 0<tr w.f w.r := by
  obtain ⟨G,hG⟩ := hv
  rw [h.east_sign];exact div_pos (h.east_need hG.1.1 hG.2.2).2.1 h.v

theorem aligned (ha : w.Left ∨ w.Right) (hv : occupied w.f v) : handed w.f v<0 := by
  rw [handed,Tilt.hand h.chart.1]
  rcases h.extremes ha hv with rfl|rfl
  · exact mul_neg_of_neg_of_pos (h.neg_west hv) (by rw [w.pole];exact one_div_pos.mpr h.posA)
  exact mul_neg_of_pos_of_neg (h.pos_east hv) (by rw [w.mark];exact div_neg_of_neg_of_pos (by norm_num) h.v)

theorem two_sources (hv : occupied w.f w.r) : 2≤(Zeros.sources w.f).ncard := by
  have he := h.after_gate (h.right_needs (Binest.occ_present hv)).1.le
  have hq : w.q ∈ Zeros.sources w.f := ⟨h.marked.2.1.1,h.marked.2.1.2,(h.inner he).1⟩
  have hr : w.r ∈ Zeros.sources w.f := ⟨h.marked.2.2.1,h.marked.2.2.2,h.pos_east hv⟩
  have hn : w.q≠w.r := fun e=>((neg_neg_of_pos h.hC).trans h.v).ne (congrArg Prod.fst e)
  have hfin : (Zeros.sources w.f).Finite :=
    (Zeros.finite (leading_of_good_infinity h.chart.infty.1) h.regular_roots).subset fun _ hx=>hx.1
  rw [←ncard_pair hn]
  exact ncard_le_ncard (pair_subset hq hr) hfin

end Chambers.Trine.Data.Roots