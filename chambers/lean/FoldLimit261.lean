import FoldFrame261

/-! Coincidence of the nonreal zeros, avoided throughout
the path. A small variation of the intercept keeps the
rectangular chart nonsingular at coincidence. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine Wheel Chart.Pair
variable (a : Chambers.Twin.Pair) {e t : ℝ}

def span := Real.sqrt (-4*a.cross*a.A)
def fold := a.span-a.B*a.ρ
def reach := -a.span/(2*a.cross)
def tip := a.point a.reach

theorem span_sq (h : a.Good) (hc : a.cross < 0) : a.span^2 = -4*a.cross*a.A :=
  Real.sq_sqrt (mul_nonneg (by linarith only [hc]) (a.A_pos h).le)
theorem span_pos (h : a.Good) (hc : a.cross < 0) : 0 < a.span :=
  Real.sqrt_pos.mpr (mul_pos (by linarith only [hc]) (a.A_pos h))
theorem reach_pos (h : a.Good) (hc : a.cross < 0) : 0 < a.reach :=
  div_pos_of_neg_of_neg (neg_neg_of_pos (a.span_pos h hc)) (by linarith only [hc])

theorem less_fold (h : a.Good) (he : a.Without e) : e < a.fold := by
  have hc := a.negative_cross h he
  have ht := a.span_sq h hc
  have hh := a.span_pos h hc
  unfold Without at he;unfold fold
  nlinarith only [he,ht,hh]

theorem up_to (h : a.Good) (he : a.Without e) (ht : t ∈ Ico e a.fold) : a.Without t := by
  have hc := a.negative_cross h he
  have hv := a.span_sq h hc
  have hh := a.span_pos h hc
  unfold Without at he ⊢
  have h₁ : -a.span < e+a.B*a.ρ := by nlinarith only [he,hv,hh]
  have h₂ := ht.2;unfold fold at h₂
  have h₃ : 0 < a.span+(t+a.B*a.ρ) := by linarith only [h₁,ht.1]
  linarith only [hv,mul_pos h₃ (show 0 < a.span-(t+a.B*a.ρ) by linarith only [h₂])]

theorem collision (h : a.Good) (hc : a.cross < 0) :
    vel (a.form a.fold) a.tip = 0 ∧ det (a.form a.fold) a.tip = 0 := by
  have ht := a.span_sq h hc
  have hh := hc.ne
  have hz : a.cross*a.reach^2 = -a.A := by unfold reach;field_simp;linarith only [ht]
  have hs : a.span*a.reach = 2*a.A := by unfold reach;field_simp;linarith only [ht]
  have hv : vel (a.form a.fold) a.tip = 0 := by
    unfold tip;rw [pt_motion]
    ext
    · rfl
    dsimp only [Prod.snd_zero]
    unfold fold;linarith only [hz,hs]
  refine ⟨hv,?_⟩
  rw [(a.other h hv (a.reach_pos h hc).ne').2]
  change -a.g*(a.A+a.cross*a.reach^2) = 0
  rw [hz,add_neg_cancel,mul_zero]

theorem continuous_lam (M : Matrix2) : Continuous (fun r => (a.vary r).lam M (a.vary r).fold) := by
  unfold lam fold span cross A B vary
  fun_prop

theorem generic {M : Matrix2} (h : a.Frame M) (hg : a.Good) (hc : a.cross < 0) (hm : a.μ ≠ 0) :
    ∃ᶠ r in 𝓝 a.ρ, ((a.vary r).lam M (a.vary r).fold)^2 ≠ 1 := by
  let F := fun r => (a.vary r).lam M (a.vary r).fold
  by_contra! hn
  have ha : F a.ρ^2 = 1 := hn.self_of_nhds
  have ht : F a.ρ ≠ -F a.ρ := by intro hv; nlinarith only [hv,ha]
  have he : ∀ᶠ r in 𝓝 a.ρ, F r = F a.ρ := by
    filter_upwards [hn,(a.continuous_lam M).continuousAt.eventually_ne ht] with r hr hu
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp (hr.trans ha.symm)).resolve_right hu
  let u := determinant M*F a.ρ
  let v := M.1.2*a.g-M.2.2*a.B
  let b := -4*a.cross*a.v*M.2.2^2
  have hb : 0 < b := mul_pos (mul_pos (by linarith only [hc]) hg.2.1)
    (sq_pos_of_ne_zero (h.normal hg hm).1)
  have hp : ∀ᶠ r in 𝓝 a.ρ, (u-v*r)^2 = b*(1-r^2) := by
    have hr : Continuous (fun r : ℝ => r^2) := by fun_prop
    filter_upwards [he,hr.continuousAt.eventually_lt continuousAt_const hg.2.2] with r hr hh
    have hsq := (a.vary r).span_sq ⟨hg.1,hg.2.1,hh⟩ hc
    have hu : u-v*r = M.2.2*(a.vary r).span := by
      unfold u;rw [←hr];unfold F lam
      rw [mul_div_cancel₀ _ h.direct.ne']
      unfold fold v B vary;dsimp only;ring
    rw [hu,mul_pow,hsq];unfold b cross A vary;dsimp only;ring
  obtain ⟨l,r,⟨hl,hr⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hp
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min (sub_pos.mpr hl) (sub_pos.mpr hr))
  have hL := hs (show a.ρ-t ∈ Ioo l r by constructor <;> linarith only [(lt_min_iff.mp ht').1,hr,ht])
  have hR := hs (show a.ρ+t ∈ Ioo l r by constructor <;> linarith only [(lt_min_iff.mp ht').2,hl,ht])
  have hM := hp.self_of_nhds
  change (u-v*(a.ρ-t))^2 = b*(1-(a.ρ-t)^2) at hL
  change (u-v*(a.ρ+t))^2 = b*(1-(a.ρ+t)^2) at hR
  linarith only [hL,hR,hM,mul_pos (add_pos_of_nonneg_of_pos (sq_nonneg v) hb) (sq_pos_of_pos ht)]

end Chambers.Twin.Pair
