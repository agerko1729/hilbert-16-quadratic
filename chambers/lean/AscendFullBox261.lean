import AscendLargerBound261

/-! Closed profile estimates in the mixed saddle chart. -/
open Set
noncomputable section
namespace Chambers.Ascend
open FourCycles Saddle One
variable {p : Params} {b : Positive.Profile} {m : Plane} {y : ℝ} {G : Orbit}

structure FullBox (p : Params) (b : Positive.Profile) : Prop extends Positive.Represents p b where
  left : p.A≤b.ρ
  cutoff : (1+2*index p)^2≤b.S
  either : Box p b ∨ (p.q≤1/3 ∧ p.A≤p.k/(1+p.q) ∧ b.ρ≤ index p)

theorem Stack.full_box (t : Stack p m) (hp : LargerSide p) (hb : 0≤p.β) :
    ∃ b, FullBox p b := by
  obtain ⟨b,h,hd,hs,_,hv⟩ := t.larger_region hp hb
  have hr : p.A≤b.ρ := by unfold Positive.Profile.d at hd;rw [h.A] at hd;linarith
  refine ⟨b,h,hr,by rw [←cutoff_eq h];exact hs.le,?_⟩
  rcases hv with hv|⟨h₁,h₂,h₃⟩
  · exact .inl (Box.of_domain h hd hv)
  exact .inr ⟨h₁,h₂.le,h₃.le⟩

namespace FullBox
theorem basic (h : FullBox p b) : 0<p.A ∧ 0<p.q ∧ p.q<1 :=
  ⟨h.A ▸ b.A_pos,h.q ▸ b.q_pos,h.q ▸ b.q_lt⟩
theorem idx (h : FullBox p b) : 0< index p :=
  div_pos (sub_pos.mpr h.basic.2.2) h.basic.2.1
theorem one (h : FullBox p b) : 1<b.S := by nlinarith only [h.idx,h.cutoff]
theorem hp (h : FullBox p b) : p.saddleRange :=
  p.saddleRange_of_positive h.basic.1 h.basic.2.1 h.basic.2.2
theorem mirror (h : FullBox p b) : p.flipped.saddleRange :=
  p.flipped.saddleRange_of_positive (one_div_pos.mpr h.basic.1) h.basic.2.1 h.basic.2.2
theorem up (h : FullBox p b) : 0<b.flip.d := by
  rw [b.flip_d]
  exact div_pos (sub_pos.mpr h.one) b.A_pos

theorem low_one (h : FullBox p b) : p.k/(1+p.q)<1 := by
  rw [div_lt_iff₀ (by linarith [h.basic.2.1])]
  unfold Params.k
  linarith [h.basic.2.1]

theorem right_bound (h : FullBox p b) : p.A*(1-p.q)<1+p.q := by
  rcases h.either with hi|hl
  · exact hi.right_bound
  have hv := hl.2.1.trans_lt h.low_one
  have hk := mul_lt_mul_of_pos_right hv (sub_pos.mpr h.basic.2.2)
  linarith only [hk,h.basic.2.1]

theorem strict (h : FullBox p b) {P : ℝ → ℝ} {r : ℝ}
    (hΓ : G⊆upperHalfPlane) (hP : ReturnAt p.flipped.field G P r) : deriv P r<1 := by
  rcases h.either with hi|hl
  · exact hi.strict hΓ hP
  by_contra! hn
  obtain ⟨_,_,hi|hi⟩ := ChamberInputs.positive_source_domain h.mirror h.toRepresents.flip h.up hΓ hP hn
  · exact hi.q.not_ge hl.1
  have ht : 1/p.A<p.k/(1+p.q) := hi.2.2.1
  have hu := (div_lt_iff₀ h.basic.1).mp (ht.trans h.low_one)
  linarith only [hu,hl.2.1,h.low_one]

theorem positive_N (h : FullBox p b) (ha : 1-p.q < p.A*(1+p.q)) : 0<N p y := by
  have hq := h.basic.2.1
  have hk := sub_pos.mpr h.basic.2.2
  have hh := h.right_bound
  have he : 4*p.q*N p y =
      (1+p.q)*(2*p.q*y+(1-p.q)*(p.A-1))^2 +
        (1-p.q)*(1+p.q-p.A*(1-p.q))*(p.A*(1+p.q)-(1-p.q)) := by unfold N;ring
  apply pos_of_mul_pos_right _ (show 0≤4*p.q by positivity)
  rw [he]
  positivity

theorem negative_N (h : FullBox p b) (hy : y<0) : 0<N p y := by
  have ha := h.basic.1
  have hq := h.basic.2.1
  have hk := sub_pos.mpr h.basic.2.2
  rcases lt_or_ge 1 p.A with hh|hh
  · exact h.positive_N (by nlinarith)
  have hv := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hh) hy.le
  rw [N,show (1-p.q)*(p.A-1)*(1+p.q)*y=(1-p.q)*(1+p.q)*((p.A-1)*y) by ring]
  positivity

theorem short (h : FullBox p b) (hy : -1≤y) (hr : y<p.A) (he : y≠0) (hn : 0≤N p y) : 0<p.R y := by
  rw [decomposition h.hp he,h.correction_eq]
  have hq := h.basic.2.1
  have hk := sub_pos.mpr h.basic.2.2
  have ha := sub_pos.mpr hr
  have hh : 0≤1+y := by linarith
  exact sub_pos.mpr (lt_of_lt_of_le
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg b.u_pos (sub_neg.mpr (hr.trans_le h.left)))
      (by linarith [h.one])) (by positivity))

theorem opposite (h : FullBox p b) (hy : y∈Ico (-1) 0) : 0<p.R y :=
  h.short hy.1 (hy.2.trans h.basic.1) hy.2.ne (h.negative_N hy.2).le

theorem weak (h : FullBox p b) : 0≤p.R p.A := by
  rw [decomposition h.hp h.basic.1.ne',h.correction_eq,sub_self,zero_mul,zero_mul,zero_div,zero_sub]
  exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos b.u_pos.le (sub_nonpos.mpr h.left)) (add_pos h.basic.1 b.S_pos).le)

open Confinement in
theorem back (h : FullBox p b) (hg : p.field.PeriodicOrbit G)
    (he : p.field.eval m=0) (hy : m.2<0) (hs : Surrounds G m) : p.field.hyperbolic G := by
  have ha := h.basic.1
  let u := p.flipConjugacy ha.ne'
  have hu : ContDiff ℝ 3 u.map := by change ContDiff ℝ 3 p.flipPoint; unfold Params.flipPoint;fun_prop
  have hpos : 0<(u.map m).2 := by
    change 0<(p.flipPoint m).2
    simp only [Params.flipPoint]
    exact div_pos (neg_pos.mpr hy) ha
  have ht := upper_orbit (u.periodic hg) (Conjugacy.surrounds_map u.map hs) (u.equilibrium he) hpos
  obtain ⟨s⟩ := Retention.section_exists hg
  let t := s.return_at hg
  obtain ⟨Q,hQ,hm⟩ := u.returnAt t hu
  have hq := h.strict ht hQ
  refine ⟨_,_,t,?_⟩
  intro h₁
  rcases hm with ⟨_,rfl⟩|⟨_,he⟩
  · exact hq.ne h₁
  rw [h₁,one_mul] at he
  exact hq.ne he

end FullBox
end Chambers.Ascend
