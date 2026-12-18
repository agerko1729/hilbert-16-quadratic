import TestChange261
open Set
noncomputable section
namespace Chambers.Tests
open FourCycles
variable {p : Params} {m n : Plane} {s : ℝ}

theorem flip_trace (h : 0 < p.A) (z : Plane) :
    p.flipped.field.trace ((p.flipConjugacy h.ne').map z) =
      (p.flipConjugacy h.ne').scale*p.field.trace z := by
  change p.flipped.field.trace (p.flipPoint z) = (-p.A)⁻¹*p.field.trace z
  simp [Field.trace,Poly.dx,Poly.dy,Params.field,Params.flipped,Params.flipPoint]
  field_simp; ring

theorem Signed.flip (h : 0 < p.A) (hs : s ≠ 0)
    (hh : Signed p.flipped.field (p.flipPoint n) s) : Signed p.field n (-s) := by
  let u := p.flipConjugacy h.ne'
  have hc : ContDiff ℝ 3 u.map := by change ContDiff ℝ 3 p.flipPoint; unfold Params.flipPoint; fun_prop
  have hm := hh.pull u hc (flip_trace h n)
  refine hm.rescale ?_
  change 0 < -s*(s*(-p.A)⁻¹)
  rw [inv_neg]
  nlinarith only [mul_pos (mul_self_pos.mpr hs) (inv_pos.mpr h)]

theorem present_match (hp : p.saddleRange) (he : p.field.eval m=0) (hm : 0 < m.2)
    (hg : Present p.field m) : p.α=0 ∨ Saddle.matched p := by
  rcases hg with ht|⟨G,hG,hc⟩
  · have hb := data hp he hm
    rw [hb.2,Params.h] at ht
    have ha : m.2=p.A := sub_eq_zero.mp ((mul_eq_zero.mp ((div_eq_zero_iff.mp ht).resolve_right hm.ne')).resolve_right (by linarith))
    simp [Params.α,←ha,hb.1]
  exact .inr (sides hp he hm hG hc).2.1

theorem residues (hp : p.indefinite) (hl : p.α=0 ∨ Saddle.matched p)
    (hr : p.flipped.α=0 ∨ Saddle.matched p.flipped) :
    p.β ≤ 0 ∧ p.flipped.β ≤ 0 := by
  have hf := p.flipped_indefinite hp
  obtain ⟨a,b⟩ := p.flipped_residues hp.1
  have hu (q : Params) (h : q.indefinite) (hb : q.β=0) (ha : q.α=0 ∨ Saddle.matched q) : 0 ≤ q.α := by
    rcases ha with he|he
    · rw [he]
    by_contra! hn
    linarith only [hb,(Saddle.source_test q h hn.le he).1,Saddle.theta_pos q h]
  rcases hl with hl|hl
  · have hv : p.flipped.β=0 := by simp [b,hl]
    have he := hu _ hf hv hr
    rw [a,le_div_iff₀ hp.1] at he
    exact ⟨by linarith,hv.le⟩
  rcases hr with hr|hr
  · rw [a,div_eq_zero_iff] at hr
    have hv := neg_eq_zero.mp (hr.resolve_right hp.1.ne')
    rw [b]
    exact ⟨hv.le,div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hu _ hp hv (.inr hl))) hp.1.le⟩
  have ha := Saddle.two_sinks p hp hl hr
  exact ⟨ha.1.2.le,ha.2.2.le⟩

theorem one_both (hp : p.oneDirection) (hq : p.q < 0)
    (he : p.field.eval m=0) (hm : 0 < m.2) (hv : p.field.eval n=0) (hn : n.2 < 0) :
    Signed p.field m 1 ∧ Signed p.field n (-1) := by
  let u := p.flipConjugacy hp.1.ne'
  have hc : p.flipped.oneDirection := ⟨one_div_pos.mpr hp.1,hp.2⟩
  have hu : 0 < (u.map n).2 := div_pos (neg_pos.mpr hn) hp.1
  exact ⟨one hp hq he hm,(one hc hq (u.equilibrium hv) hu).flip hp.1 one_ne_zero⟩

theorem three_both (hp : p.indefinite) (he : p.field.eval m=0) (hm : 0 < m.2)
    (hv : p.field.eval n=0) (hn : n.2 < 0) (h₁ : Present p.field m) (h₂ : Present p.field n) :
    Signed p.field m (-1) ∧ Signed p.field n 1 := by
  let u := p.flipConjugacy hp.1.ne'
  have hf := p.flipped_indefinite hp
  have hu : 0 < (u.map n).2 := div_pos (neg_pos.mpr hn) hp.1
  have hh := present_match (p.saddleRange_of_cases (.inl hp)) he hm h₁
  have hj := present_match (p.flipped.saddleRange_of_cases (.inl hf)) (u.equilibrium hv) hu
    (h₂.map u (flip_trace hp.1 n))
  obtain ⟨ha,hb⟩ := residues hp hh hj
  have hz := three hf (hb.trans (Saddle.theta_pos _ hf).le) (u.equilibrium hv) hu
  exact ⟨three hp (ha.trans (Saddle.theta_pos _ hp).le) he hm,by simpa using hz.flip hp.1 (by norm_num)⟩

end Chambers.Tests
