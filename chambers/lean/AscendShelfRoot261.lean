import AscendShelfReach261

/-! Closed bounds on the roots of the corrected
force at a weak-pair limit. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles One Saddle
open Bautin (model)
variable {p : Params} {b : Positive.Profile} {x : ℝ}

def secondRoot (p : Params) := 1+p.β/(-p.θ)

theorem FullBox.cut (h : FullBox p b) : (1+2*index p)^2≤secondRoot p := by
  have he := h.correction_eq (-1)
  unfold Positive.correction at he
  have hh : (1+p.A)*p.β=(1+b.ρ)*(b.S-1)*b.u := by linarith only [he]
  have hd : (1+p.A)*((b.S-1)*b.u)≤(1+p.A)*p.β := by
    rw [hh,mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [h.left])
      (mul_nonneg (sub_nonneg.mpr h.one.le) b.u_pos.le)
  have hu := (mul_le_mul_iff_right₀ (add_pos zero_lt_one h.basic.1)).mp hd
  have hβ := (le_div_iff₀ b.u_pos).mpr hu
  unfold secondRoot
  rw [←h.toRepresents.u_eq]
  linarith only [h.cutoff,hβ]

theorem TwinTest.index (h : TwinTest p) : 1/3<p.q := by
  by_contra! hn
  obtain ⟨_,_,_,s,_⟩ := h.tests
  obtain ⟨_,_,hr,hh⟩ := s.repeller
  obtain ⟨_,_,_,hg,_,hP,hd⟩ := middle hr hh
  obtain ⟨_,_,d,he⟩ := Saddle.flights_of_return h.range.hp hg hP
  have hv := h.focus.toRegularEnd.duration (.inl hn) (d.paired h.range.hp)
  rw [he,Real.one_le_exp_iff,sub_nonneg] at hd
  exact hv.not_ge hd

theorem pole_of (h : LargerSide p) (hh : height p (base p)=0) : p.α=0 := by
  simp [Params.α,height_eq h.hp,hh]

theorem pole_roots (h : LargerSide p) (hh : height p (base p)=0) (hb : 0<p.β) :
    ∃ b, Positive.Represents p b ∧ b.ρ=p.A ∧ b.S=secondRoot p := by
  have hα := pole_of h hh
  have ht := neg_pos.mpr h.theta
  have hr : 0<secondRoot p := add_pos zero_lt_one (div_pos hb ht)
  have hl : Positive.correction p p.A=0 := by simp [Positive.correction,hα]
  have hu : Positive.correction p (-secondRoot p)=0 := by
    unfold Positive.correction
    rw [hα]
    unfold secondRoot
    field_simp [h.theta.ne];ring
  obtain ⟨b,hb'⟩ := Positive.represents_of_roots p h.left h.right h.pos h.theta.le
    (fun _ => .inr hb.ne') h.pos hr hl hu
  rw [hb'.correction_eq,mul_eq_zero,mul_eq_zero] at hl hu
  have h₁ := (hl.resolve_right (add_pos h.pos b.S_pos).ne').resolve_left b.u_pos.ne'
  have h₂ := hu.resolve_left (not_or.mpr ⟨b.u_pos.ne',by linarith [b.ρ_pos]⟩)
  exact ⟨b,hb',by linarith only [h₁],by linarith only [h₂]⟩

theorem pole_box (h : LargerSide p) (hh : height p (base p)=0) (hq : 1/3<p.q)
    (ha : p.A≤largeRadius p) (hs : (1+2*index p)^2≤secondRoot p) : ∃ b,FullBox p b := by
  have hi : 0 < index p := div_pos (sub_pos.mpr h.right) h.left
  have hp : 0<p.β := by
    apply (div_pos_iff_of_pos_right (neg_pos.mpr h.theta)).mp
    unfold secondRoot at hs
    nlinarith only [hi,hs]
  obtain ⟨b,hb,hr,he⟩ := pole_roots h hh hp
  have hh : Box p b := ⟨hb,hq,ha,hr.ge,he.symm ▸ hs,.inr (by linarith [h.pos])⟩
  exact ⟨b,hb,hh.left,hh.cutoff,.inl hh⟩

end Chambers.Ascend