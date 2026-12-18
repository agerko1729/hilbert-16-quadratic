import AscendEachStrong261

/-! A compact positive-profile box for every fixed
    pair of leading coefficients. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles (Params)
open FourCycles.Positive (Profile Represents)
open Bautin (model)
variable {p : Params} {b : FourCycles.Positive.Profile}

def slack (p : Params) := Shelf.red p p.A p.e

theorem slack_eq (h : LargerSide p) : slack p=p.α+p.β := by
  unfold slack Shelf.red
  rw [p.interpolate_e h.pos h.hp.2.2.2]
  ring

theorem flipped_top (h : LargerSide p) : p.flipped.R p.flipped.A=p.R (-1)/p.A^2 := by
  rw [p.flipped_R h.pos.ne']
  have he : -p.A*p.flipped.A= -1 := by unfold Params.flipped;field_simp [h.pos.ne']
  rw [he]

theorem slack_flip (h : LargerSide p) : slack p.flipped = -slack p/p.A := by
  rw [slack_eq h.mirror,slack_eq h]
  unfold Params.α Params.β
  rw [flipped_top h,p.flipped_R h.pos.ne',neg_mul_neg,mul_one]
  have ha : 1+p.A≠0 := by linarith only [h.pos]
  have hb : p.A+1≠0 := by linarith only [h.pos]
  rw [show p.flipped.A=1/p.A from rfl]
  field_simp [h.pos.ne'];ring

theorem Strong.top (h : Strong p) : 0<p.R p.A :=
  (height_eq h.toLargerSide.hp).trans_gt ((wide_alpha h.toLargerSide).mp h.hot)
theorem Strong.bottom (h : Strong p) : 0<p.R (-1) := by
  have ht := h.flip.top
  rw [flipped_top h.toLargerSide,div_pos_iff_of_pos_right (sq_pos_of_pos h.pos)] at ht
  exact ht

structure Plank (p : Params) (b : FourCycles.Positive.Profile) : Prop extends Represents p b where
  band : Band p
  upper : p.A≤b.ρ
  lower : 1≤b.S

theorem Strong.plank (h : Strong p) : ∃b,Plank p b := by
  obtain ⟨b,hb⟩ := h.data.choose_spec.profile
  have ht := h.top
  have hs := h.bottom
  rw [(Fence.Two.levels hb).1] at ht
  rw [(Fence.Two.levels hb).2] at hs
  have hd := pos_of_mul_pos_right (pos_of_mul_pos_left ht (add_pos h.pos b.S_pos).le) b.u_pos.le
  have hg := pos_of_mul_pos_right hs (mul_nonneg b.u_pos.le (add_pos b.ρ_pos zero_lt_one).le)
  rw [FourCycles.Positive.Profile.d,hb.A] at hd
  exact ⟨b,hb,h.band,(sub_pos.mp hd).le,(sub_pos.mp hg).le⟩

theorem Plank.limit (h : Plank p b) : b.ρ<4*p.A ∧ b.S<4 := by
  open FourCycles.One in
  let w := h.band.toLargerSide
  have hv : B p*Pi b<2 := by
    rw [Pi,h.A,←mul_div_assoc,div_lt_iff₀ w.pos]
    linarith only [h.band.cap h.toRepresents,mul_lt_mul_of_pos_left (bounds w).2.2.2.1 w.pos]
  have he := limit_four w hv
  rw [Pi,h.A,div_lt_iff₀ w.pos] at he
  exact ⟨lt_of_le_of_lt (le_mul_of_one_le_right b.ρ_pos.le h.lower) he,
    lt_of_mul_lt_mul_left ((mul_le_mul_of_nonneg_right h.upper b.S_pos.le).trans_lt (he.trans_eq (mul_comm _ _))) w.pos.le⟩

theorem Plank.weight (h : Plank p b) : b.u*denominator p<1 := by
  let w := h.band.toLargerSide
  have ha := den_pos w
  have ht : unit p*denominator p=τ p := div_mul_cancel₀ _ ha.ne'
  have he : b.u=B p*unit p := by rw [←theta w,h.u_eq]
  rw [he,mul_assoc,ht]
  linarith only [(width w).2,mul_lt_mul_of_pos_right (bounds w).2.1 (width w).1]

theorem Strong.below (h : Strong p) {y : ℝ} (hy : y∈Ioc 0 p.A) : 0<p.R y := by
  obtain ⟨m,hm,_⟩ := h.descends
  exact (hm.sign_R hy.1).1.mpr (hy.2.trans_lt ((hm.sign_R h.pos).1.mp h.top))

end Chambers.Ascend.Duets.OneEach