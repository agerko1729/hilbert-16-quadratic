import AscendValePace261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

open FourCycles Confinement
open Shelf (grade)
variable {x : ℝ}

theorem cut_strict (h : Mark p) (hg : 0<grade p) : p.f p.p<p.θ/p.β := by
  have ha := add_pos zero_lt_one h.range.1
  have hk := h.k_pos
  have hb := h.theta.trans h.toArea.back
  have he : (p.θ-p.β*p.f p.p)*(p.k*(1+p.A)^2)=grade p := by
    rw [grade_eq h]
    unfold Params.f Params.p qsign
    field_simp;unfold Params.k;ring
  have ht := pos_of_mul_pos_left (he.symm ▸ hg) (mul_nonneg hk.le (sq_nonneg _))
  rw [lt_div_iff₀ hb,mul_comm]
  exact sub_pos.mp ht

private theorem gap_derivs {P : ℝ → ℝ} (h : AnalyticAt ℝ P x) :
    deriv (P-id) x = deriv P x - 1 ∧ deriv (deriv (P-id)) x = iteratedDeriv 2 P x := by
  have he : deriv (P-id) =ᶠ[𝓝 x] fun y => deriv P y - 1 := by
    filter_upwards [h.eventually_analyticAt] with y hy
    exact (hy.differentiableAt.hasDerivAt.sub (hasDerivAt_id _)).deriv
  refine ⟨he.eq_of_nhds,?_⟩
  rw [he.deriv_eq,(h.deriv.differentiableAt.hasDerivAt.sub_const 1).deriv,
    iteratedDeriv_succ (n := 1),iteratedDeriv_one]


theorem curve_positive (h : Mark p) (hg : 0<grade p) (u : Cross p m x)
    (hr : deriv (δ p m) x=0) : 0<deriv (deriv (δ p m)) x := by
  change deriv (rayReturn p.field m-id) x=0 at hr
  change 0<deriv (deriv (rayReturn p.field m-id)) x
  obtain ⟨he,ht⟩ := gap_derivs (u.ray.regular u.zero).1
  rw [he,sub_eq_zero] at hr
  rw [ht]
  rcases h.ne.lt_or_gt with hq|hq
  · exact ChamberNegative.neutral_nonsink h.range.1 h.low hq h.theta h.pole.le u.zero u.pos u.ray.pos u.hit hr
  exact ChamberInputs.smaller_weak_minimum h.range hq h.high h.pole h.theta h.toArea.back
    (cut_strict h hg) u.zero u.pos u.ray.pos u.hit hr

theorem right_pos {f : ℝ → ℝ} (hf : AnalyticAt ℝ f x) (hz : f x=0)
    (hd : deriv f x=0) (hdd : 0<deriv (deriv f) x) : ∀ᶠ s in 𝓝[>] x,0<f s := by
  have h : ∀ᶠ y in 𝓝 x, x<y → 0<deriv f y := by
    filter_upwards [eventually_nhdsWithin_sign_eq_of_deriv_pos hdd hd] with y hy hxy
    exact sign_eq_one_iff.mp (hy.trans (sign_pos (sub_pos.mpr hxy)))
  obtain ⟨l,r,hx,hr⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h.and hf.eventually_analyticAt)
  filter_upwards [Ioo_mem_nhdsGT hx.2] with s hs
  have sub : Icc x s ⊆ Ioo l r := fun _ hy => ⟨hx.1.trans_le hy.1,hy.2.trans_lt hs.2⟩
  have mono : StrictMonoOn f (Icc x s) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun y hy => (hr (sub hy)).2.continuousAt.continuousWithinAt)
    rw [interior_Icc]
    exact fun y hy => (hr (sub (Ioo_subset_Icc_self hy))).1 hy.1
  exact hz.symm.trans_lt (mono (left_mem_Icc.mpr hs.1.le) (right_mem_Icc.mpr hs.1.le) hs.1)

theorem lift_right (h : Mark p) (hg : 0<grade p) (u : Cross p m x)
    (hr : deriv (δ p m) x=0) {L : ℝ} (hl : L∈Ioc 0 x) (hu : δ p m L≠0) :
    ∃ R,x<R ∧ 0<δ p m R ∧ ∀ s∈Icc L R,HasRay p.field m s := by
  obtain ⟨R,hR,_,hh⟩ := Last.right_window u hl hu
  have hd : AnalyticAt ℝ (δ p m) x := ((u.ray.regular u.zero).1.sub analyticAt_id)
  obtain ⟨s,hs,hw⟩ := ((right_pos hd (sub_eq_zero.mpr u.fix) hr (curve_positive h hg u hr)).and
    (Ioo_mem_nhdsGT hR)).exists
  exact ⟨s,hw.1,hs,fun r ht => hh r ⟨ht.1,ht.2.trans hw.2.le⟩⟩

end Chambers.Ascend.Basin.Vale
