import BinestChart261

/-! The high positive index is incompatible with occupied
marks on opposite sides. This uses the two opposed flight
residues from the pinned proof. -/
open Set
noncomputable section
namespace Chambers.Binest
open Chambers.Affine Wheel Chart
open Offset (Raw)
variable {f : Coeff}

theorem output (h : Twins f) (hr : Rect f) :
    ∃ p q, occupied f p ∧ occupied f q ∧ 0 < p.2 ∧ q.2 < 0 := by
  obtain ⟨p,q,hp,hq,hn⟩ := h
  have ht := opposite hp hq hn
  rw [Tilt.hand hr,Tilt.hand hr] at ht
  rcases mul_neg_iff.mp ht with h|h
  · exact ⟨p,q,hp,hq,h⟩
  exact ⟨q,p,hq,hp,h.2,h.1⟩

open FourCycles in
theorem not_high {p : Params} {x y : Plane} (h : p.oneDirection)
    (ha : x ∈ p.field.marks) (hb : y ∈ p.field.marks) (hx : 0 < x.2) (hy : y.2 < 0) :
    p.q < 0 := by
  rcases h.2.1 with hq|hq
  · exact hq
  have hf := p.flipped_oneDirection h
  have hb' := (p.flipConjugacy h.1.ne').mark hb
  have hv : 0 < (p.flipPoint y).2 := div_pos (neg_pos.mpr hy) h.1
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb'
  obtain ⟨z⟩ := (Saddle.regular_nest (p.saddleRange_of_cases (.inr h)) hx).flight a ha
  obtain ⟨w⟩ := (Saddle.regular_nest (p.flipped.saddleRange_of_cases (.inr hf)) hv).flight b hb
  have h₁ := (One.high_index p h hq z).2
  have h₂ := (One.high_index p.flipped hf hq w).1
  rw [(p.flipped_residues h.1).1,div_pos_iff_of_pos_right h.1,neg_pos] at h₂
  exact (h₁.not_ge h₂.le).elim

theorem low_index (h : Twins f) (hf : f ∈ U) (hr : Rect f)
    (hg : gap f < 0) (hl : leadingTag f = 0) : f 3 < 0 := by
  rcases mul_pos_iff.mp (positive hf hr hl) with hp|hp
  swap
  · exact hp.1
  have hh : 1 < f 3 := by
    by_contra! h'
    have := mul_nonneg (sub_nonneg.mpr h') hp.2.le
    unfold gap at hg;linarith only [this,hg,sq_nonneg (f 4)]
  let c := Tests.chart (raw f)
  have he : field f = c.field := (congrArg field (make_raw hr)).symm.trans (Tests.spec _)
  obtain ⟨x,y,hx,hy,hx',hy'⟩ := output h hr
  have hx'' : x ∈ c.field.marks := by rw [←he];exact hx
  have hy'' : y ∈ c.field.marks := by rw [←he];exact hy
  obtain ⟨w⟩ := Tests.roots (N_pos h hf hr)
  have hw : w.params.oneDirection := by
    refine ⟨div_pos w.hr w.hs,.inr hh,?_,?_⟩
    · change f 3 ≠ -(1/2)
      linarith only [hh]
    change 1+4*(1-f 3)*(f 5/(f 4)^2)<0
    have hb : f 4 ≠ 0 := w.B_ne
    rw [show 1+4*(1-f 3)*(f 5/(f 4)^2) = gap f/(f 4)^2 by unfold gap;field_simp]
    exact div_neg_of_neg_of_pos hg (sq_pos_of_ne_zero hb)
  exact not_high hw (w.change.mark hx'') (w.change.mark hy'') (Tests.Roots.mot w hx') (Tests.Roots.neg w hy')

theorem align (h : Twins f) (hf : f ∈ U) (hl : leadingTag f = 0) :
    ∃ M u g, 0 < determinant M ∧ Pushes M u f g ∧ Rect g ∧ Shape g ∧ JoinedIn U f g := by
  by_cases ht : angularTag f = 1
  · obtain ⟨M,u,g,hm,hM,hr,hj⟩ := one_rect h hf
    obtain ⟨ha,hb⟩ := tags_eq (mk_eq_of_joined hj.joined_subtype)
    have hr' := gap_neg hj.target_mem hr (ha.symm.trans ht)
    exact ⟨M,u,g,hm,hM,hr,.inl ⟨low_index (h.push hM) hj.target_mem hr hr' (hb.symm.trans hl),hr'⟩,hj⟩
  have h₃ : angularTag f = 3 := by
    unfold angularTag Binary.angularClass at ht ⊢
    split at ht <;> simp_all
  have ha := Chart.form hf h₃ (by omega)
  obtain ⟨M,u,hm,hM,hj⟩ := Chart.normalize hf h₃ (by omega)
  have hb : leadingTag (transform f) = 0 := (tags_eq (mk_eq_of_joined hj.joined_subtype)).2.symm.trans hl
  obtain ⟨h₁,h₂,h₃,_⟩ := ha.tags.resolve_right (by rintro ⟨_,_,h'⟩;omega)
  exact ⟨M,u,_,hm,hM,ha.1,.inr ⟨h₁,h₂,h₃⟩,hj⟩

end Chambers.Binest
