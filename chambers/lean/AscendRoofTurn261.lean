import AscendRoofRate261
/-! Force signs at recurrent extrema of the ordinate. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Spring
open FourCycles (Params)
open Bautin (model)
open Bautin.Sky (g)
variable {p : Params} {z : ℝ → Space} {s : ℝ}

theorem min_local {y D H : ℝ → ℝ} {r : ℝ} (hH : ∀ t, 0<H t) (hd : ∀ t, HasDerivAt y (H t * D t) t)
    {c : ℝ} (hy : IsLocalMin y c) (hr : HasDerivAt D r c) : D c=0 ∧ 0≤r := by
  have he : H c*D c=0 := hy.hasDerivAt_eq_zero (hd c)
  have h₀ := (mul_eq_zero.mp he).resolve_left (hH c).ne'
  refine ⟨h₀,?_⟩
  by_contra! hn
  have he : ∀ᶠ t in 𝓝[>] c, D t<0 := by
    have h := eventually_nhdsWithin_sign_eq_of_deriv_pos (f:=fun t => -D t)
      (by rw [hr.fun_neg.deriv];exact neg_pos.mpr hn) (by simp [h₀])
    filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht ht'
    exact neg_pos.mp (sign_eq_one_iff.mp (ht.trans (sign_pos (sub_pos.mpr ht'))))
  obtain ⟨δ,hδ,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  have hu : StrictAntiOn y (Icc c δ) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun t _ => (hd t).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro t ht
    rw [(hd t).deriv]
    exact mul_neg_of_pos_of_neg (hH _) (he ht)
  have hs : ∀ᶠ t in 𝓝[>] c, y c≤y t := nhdsWithin_le_nhds hy
  obtain ⟨t,ht,h'⟩ := (hs.and (Ioo_mem_nhdsGT hδ)).exists
  exact (hu ⟨le_rfl,hδ.le⟩ (Ioo_subset_Icc_self h') h'.1).not_ge ht

theorem local_force {c : ℝ} (h : Trajectory (model p) z) (hw : ∀ t, 0<(z t).2)
    (hn : vel (model p) (affine (z c))≠0)
    (hy : 0<(affine (z c)).2) (hs : s≠0)
    (he : IsLocalMin (fun t => s*(affine (z t)).2) c) :
    0<s*p.R (affine (z c)).2 := by
  let a := affine ∘ z
  let X (t : ℝ) := (a t).1
  let Y (t : ℝ) := (a t).2
  let F (t : ℝ) := vel (model p) (a t)
  let H (t : ℝ) := (z t).2
  have hx (t : ℝ) : HasDerivAt X (H t*(F t).1) t := (h.affine_rate (hw t).ne').fst
  have hv (t : ℝ) : HasDerivAt Y (H t*(F t).2) t := (h.affine_rate (hw t).ne').snd
  have hu (t) : (F t).2=X t*Y t+g p := normal_eq _ _
  have hl (t) : HasDerivAt (fun i => s*Y i) (H t*(s*(X t*Y t+g p))) t := by
    rw [←hu,mul_left_comm]
    exact (hv t).const_mul s
  have hd := ((((hx c).fun_mul (hv c)).add_const (g p)).const_mul s)
  obtain ⟨h₀,hg⟩ := min_local hw hl he hd
  have ht : (F c).2=0 := (hu _).trans ((mul_eq_zero.mp h₀).resolve_left hs)
  have h₁ : F c=(p.R (Y c),0) := turn_eq hy ht
  rw [h₁] at hg
  have hne : p.R (Y c)≠0 := by
    intro e
    rw [e] at h₁
    exact hn h₁
  have hb : 0≤s*p.R (Y c) := by
    apply nonneg_of_mul_nonneg_left _ (show 0<H c*Y c from mul_pos (hw c) hy)
    dsimp only at hg
    linarith only [hg]
  exact lt_of_le_of_ne hb (mul_ne_zero hs hne).symm

theorem visits_force (hz : Trajectory (model p) z) (hw : ∀ t, 0<(z t).2)
    (hh : ∀ᶠ t in atTop, 0<(affine (z t)).2) (hs : s≠0)
    {v w : Space} (hv : v∈Limit.omega z) (hv' : 0<v.2)
    (hu : w∈Limit.omega z) (hu' : 0<w.2) (hl : s*(affine v).2<s*(affine w).2) (T : ℝ) :
    ∃ t, T<t ∧ 0<(affine (z t)).2 ∧ 0<s*p.R (affine (z t)).2 := by
  let G := fun a : Space => s*(affine a).2
  have hc (x : Space) (h : 0<x.2) : ContinuousAt G x :=
    continuousAt_const.mul (Wheel.chart_cont h).snd
  have hf : Continuous (G ∘ z) := continuous_iff_continuousAt.mpr
    (fun t => (hc _ (hw t)).comp hz.cont.continuousAt)
  obtain ⟨D,hD⟩ := eventually_atTop.mp hh
  obtain ⟨x,hl,hr⟩ := exists_between hl
  obtain ⟨a,ha,ha'⟩ := Limit.visit hu ((hc _ hu').eventually_mem (Ioi_mem_nhds hr)) (max T D)
  obtain ⟨b,hb,hb'⟩ := Limit.visit hv ((hc _ hv').eventually_mem (Iio_mem_nhds hl)) a
  obtain ⟨c,hc,hc'⟩ := Limit.visit hu ((hc _ hu').eventually_mem (Ioi_mem_nhds hr)) b
  obtain ⟨d,hd,hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc a c).Nonempty from ⟨b,hb.le,hc.le⟩) hf.continuousOn
  have he : G (z d)<x := (hmin ⟨hb.le,hc.le⟩).trans_lt hb'
  have hu : a<d := hd.1.lt_of_ne (fun h => (h ▸ ha').not_gt he)
  have hv : d<c := hd.2.lt_of_ne (fun h => (h.symm ▸ hc').not_gt he)
  have hy := hD d ((le_max_right _ _).trans (ha.trans hu).le)
  exact ⟨d,(le_max_left _ _).trans_lt (ha.trans hu),hy,
    local_force hz hw (hz.affine_moving (hw d).ne') hy hs (hmin.isLocalMin (Icc_mem_nhds hu hv))⟩

end Chambers.Ascend.Spring