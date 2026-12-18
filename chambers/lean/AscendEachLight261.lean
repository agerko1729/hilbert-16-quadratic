import AscendEachWalk261

/-! A nonpositive imbalance with a short first ordinate
    can always be removed. This includes both wide wings. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles (Params)
open Bautin (model)
variable {x : U} {p : Params} {a d t : ℝ}

def Mild (p : Params) := p.q≤2/3 ∨ p.A≤1/2
def Light (p : Params) := p.A≤1 ∧ Mild p

theorem automatic (h : Close x p) (hv : Mild p) (hd : depth p≤0) : Clear p := by
  refine ⟨h.calm (.inl ((depth_sign h.side).mp hd)),?_⟩
  rcases hv with hv|hv
  · exact h.flip.calm (.inr (.inl hv))
  apply h.flip.calm (.inr (.inr ?_))
  change 2≤1/p.A
  apply (le_div_iff₀ h.side.pos).mpr
  linarith only [hv]

theorem automatic' (h : Close x p) (hv : p.q≤2/3) : Clear p :=
  ⟨h.calm (.inr (.inl hv)),h.flip.calm (.inr (.inl hv))⟩

theorem lower_small (w : LargerSide p) (hq : 2/3<p.q) : a₀ p.q≤1/2 := by
  unfold a₀
  rw [div_le_iff₀ (add_pos zero_lt_one w.left)]
  linarith only [hq]

theorem left_tie (h : Interior x p) (hc : Central p) (hl : Light p) (hd : depth p≤0) : Balanced x := by
  let w := h.1.toLargerSide
  have hA := (central_eq w).mp hc
  have hr := h.1.plank.choose_spec.rate
  have hh : Interior x (target p p.A 0) := by
    apply along h (A:=fun _=>p.A) (D:=fun t=>t) hd continuous_const continuous_id rfl rfl
    intro u hu hv
    have hF : 0≤width p p.A u := sub_nonneg.mpr (hu.2.trans (mul_nonneg (sub_nonneg.mpr hl.1) hr.le))
    have hG : width p p.A u<opening p := sub_lt_sub_left hu.1 _
    have h₀ := h.1.span
    exact expand h.1 hv le_rfl hA.2 (.inr hA.1)
      ⟨h₀.2.1.trans hu.1,hu.2.trans_lt (sub_pos.mpr h₀.1)⟩ hF (.inl hG)
      (automatic hv hl.2 ((orient hv).1.trans_le hu.2))
  exact ⟨_,hh,hc,(depth_zero hh.1.toLargerSide).mp (orient hh.close).1⟩

theorem light (h : Interior x p) (hl : Light p) (hd : depth p≤0) : Balanced x := by
  let w := h.1.toLargerSide
  let a := a₀ p.q
  obtain ⟨h₀,h₁,h₂⟩ := ordered w.left w.right
  rcases le_total a p.A with ha|ha
  · exact left_tie h ((central_eq w).mpr ⟨ha,hl.1.trans h₂.le⟩) hl hd
  have hM (u : ℝ) (hu : u≤a) (d : ℝ) : Light (target p u d) :=
    ⟨hu.trans h₁.le,(le_or_gt p.q (2/3)).imp_right fun hq=>hu.trans (lower_small w hq)⟩
  let d := depth p
  have hr := h.1.plank.choose_spec.rate
  have hh : Interior x (target p a d) := by
    apply along h (A:=fun t=>t) (D:=fun _=>d) ha continuous_id continuous_const rfl rfl
    intro u hu hv
    have hF : 0≤width p u d := sub_nonneg.mpr (hd.trans (mul_nonneg (sub_nonneg.mpr (hu.2.trans h₁.le)) hr.le))
    have hG : width p u d<opening p := sub_lt_sub_right (mul_lt_mul_of_pos_right (sub_lt_sub_left hu.1 _) hr) _
    have h₀ := h.1.span
    have hb : -u*(product p-1)<d :=
      (mul_lt_mul_of_pos_right (neg_lt_neg hu.1) (sub_pos.mpr h₀.1)).trans h₀.2.1
    exact expand h.1 hv hu.1.le (hu.2.trans (h₁.trans h₂).le) (.inl le_rfl)
      ⟨hb,h₀.2.2⟩ hF (.inl hG) (automatic hv (hM _ hu.2 _).2 ((orient hv).1.trans_le hd))
  have hc := (central_eq hh.1.toLargerSide).mpr ⟨le_rfl,(h₁.trans h₂).le⟩
  exact left_tie hh hc (hM _ le_rfl _) ((orient hh.close).1.trans_le hd)

theorem all_matched (h : Interior x p) (he : depth p=0) : Balanced x := by
  have w := h.1.toLargerSide
  by_cases hc : Central p
  · exact ⟨_,h,hc,(depth_zero w).mp he⟩
  have hp {p : Params} (w : LargerSide p) (hc : ¬Central p) (ha : p.A≤1) : Light p := by
    refine ⟨ha,(le_or_gt p.q (2/3)).imp_right fun hq=>?_⟩
    have ht : p.A<a₀ p.q := lt_of_not_ge fun ht=> hc ((central_eq w).mpr
      ⟨ht,ha.trans (ordered w.left w.right).2.2.le⟩)
    exact ht.le.trans (lower_small w hq)
  rcases le_total p.A 1 with hi|hi
  · exact light h (hp w hc hi) he.le
  have hflip : ¬Central p.flipped := fun hh=>hc (p.flipped_flipped w.pos.ne' ▸ hh.flip w.mirror)
  have hv : p.flipped.A≤1 := (div_le_one w.pos).mpr hi
  simpa only [mirrorX_twice] using (light h.flip (hp w.mirror hflip hv) ((depth_back w).mpr he.ge)).flip

end Chambers.Ascend.Duets.OneEach