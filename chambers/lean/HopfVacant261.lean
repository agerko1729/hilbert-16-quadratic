import HopfLocal261

/-! The side of a cubic weak focus without a small periodic orbit.
The two signed launch roots of a putative orbit and the equal signs
at a tiny and a fixed positive launch would give three level crossings. -/
open Function Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.Confinement.Hopf

private theorem four_points {v : ℝ → ℝ} {x t y b : ℝ}
    (ha : AnalyticOnNhd ℝ v (Icc x b)) (hd : ∀ r ∈ Icc x b, iteratedDeriv 2 v r ≠ 0)
    (h₁ : x < t) (h₂ : t < y) (h₃ : y < b) (hx : v x = 0) (hy : v y = 0)
    (ht : 0 < v t) (hb : 0 < v b) : False := by
  let m := min (v t) (v b) / 2
  have hp : 0 < m := half_pos (lt_min ht hb)
  have hm : m < min (v t) (v b) := half_lt_self (lt_min ht hb)
  have htm : m < v t := hm.trans_le (min_le_left _ _)
  have hbm : m < v b := hm.trans_le (min_le_right _ _)
  have hv := ha.continuousOn
  obtain ⟨a,ha',hea⟩ := intermediate_value_Ioo h₁.le
    (hv.mono (Icc_subset_Icc le_rfl (h₂.trans h₃).le)) ⟨hx.symm ▸ hp,htm⟩
  obtain ⟨c,hc,hec⟩ := intermediate_value_Ioo' h₂.le
    (hv.mono (Icc_subset_Icc h₁.le h₃.le)) ⟨hy.symm ▸ hp,htm⟩
  obtain ⟨d,hd',hed⟩ := intermediate_value_Ioo h₃.le
    (hv.mono (Icc_subset_Icc (h₁.trans h₂).le le_rfl)) ⟨hy.symm ▸ hp,hbm⟩
  obtain ⟨u,hu,heu⟩ := exists_deriv_eq_zero (ha'.2.trans hc.1)
    (hv.mono (Icc_subset_Icc ha'.1.le (hc.2.trans h₃).le)) (hea.trans hec.symm)
  obtain ⟨w,hw,hew⟩ := exists_deriv_eq_zero (hc.2.trans hd'.1)
    (hv.mono (Icc_subset_Icc (h₁.trans hc.1).le hd'.2.le)) (hec.trans hed.symm)
  have hv' : ContinuousOn (deriv v) (Icc x b) := fun z hz =>
    (ha z hz).deriv.continuousAt.continuousWithinAt
  have hsub : Icc u w ⊆ Icc x b := Icc_subset_Icc (ha'.1.trans hu.1).le (hw.2.trans hd'.2).le
  obtain ⟨r,hr,he⟩ := exists_deriv_eq_zero (hu.2.trans hw.1) (hv'.mono hsub) (heu.trans hew.symm)
  exact hd r (hsub (Ioo_subset_Icc_self hr)) (by simpa [iteratedDeriv_succ] using he)

theorem oscillation {v : ℝ → ℝ} {x t y b c : ℝ}
    (ha : AnalyticOnNhd ℝ v (Icc x b)) (hd : ∀ r ∈ Icc x b, iteratedDeriv 2 v r ≠ 0)
    (h₁ : x < t) (h₂ : t < y) (h₃ : y < b) (hx : v x = 0) (hy : v y = 0)
    (ht : 0 < v t*c) (hb : 0 < v b*c) : False := by
  rcases mul_pos_iff.mp ht with hh|hh
  · exact four_points ha hd h₁ h₂ h₃ hx hy hh.1 (pos_of_mul_pos_left hb hh.2.le)
  exact four_points (v:= -v) (fun z hz => (ha z hz).neg)
    (fun z hz => by rw [iteratedDeriv_neg]; exact neg_ne_zero.mpr (hd z hz))
    h₁ h₂ h₃ (by simp [hx]) (by simp [hy]) (neg_pos.2 hh.1)
    (neg_pos.2 (neg_of_mul_pos_left hb hh.2.le))

variable {F : Field} {a : Plane}

theorem inner_sign {c : ℝ} (ha : a ∈ F.good) (ht : 0 < F.trace a * c) :
    ∀ᶠ t in 𝓝 (0:ℝ), HasRay F a t → 0 < delta F a t * c := by
  rcases mul_pos_iff.mp ht with h|h
  · exact (source_sign ha h.1).mono fun _ hh hm => mul_pos (hh hm) h.2
  · exact (sink_sign ⟨ha,h.1⟩).mono fun _ hh hm => mul_pos_of_neg_of_neg (hh hm) h.2

theorem outer_sign {n : ℕ} (P : LyapOrder F a n) (h : ZeroTrace F a) (H : Signed F a) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < Signed.gap H ((Flow.coefficients F,a),r)*P.c := by
  obtain ⟨v,hv,hv₀,he⟩ := P.leading h H
  have hpos : 0 < v 0 * P.c := by
    rw [hv₀,show turnTime F a*P.c/P.K (0,1)*P.c = turnTime F a*(P.c*P.c)/P.K (0,1) by ring]
    exact div_pos (mul_pos h.Tpos (mul_self_pos.mpr P.nz)) P.pos
  have ht := (hv.mul continuousAt_const).eventually_const_lt hpos
  filter_upwards [ht.filter_mono nhdsWithin_le_nhds,he.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht he hp
  change 0 < Signed.gap H (LyapOrder.atRad F a t)*P.c
  rw [he,mul_assoc]
  exact mul_pos (pow_pos hp n) ht

theorem vacant (P : LyapOrder F a 2) (h : ZeroTrace F a) (hz : F.eval a = 0) :
    ∃ R > (0:ℝ), ∀ᶠ d in 𝓝 (Flow.coefficients F,a),
      (Flow.field d.1).eval d.2 = 0 → 0 < (Flow.field d.1).trace d.2 * P.c →
        small (Flow.field d.1) d.2 R = ∅ := by
  obtain ⟨H⟩ := h.sectionFlow
  let v := (Flow.coefficients F,a)
  have ha := Signed.gap_analytic H
  have hn : radialJet (Signed.gap H) 2 (v,0) ≠ 0 :=
    ith_nonzero (LyapOrder.analytic H) (P.order h H)
  obtain ⟨ε,hε,hall⟩ := prod_radius (ha.eventually_analyticAt.and
    (((radialJet_analytic 2 ha).continuousAt.eventually_ne hn).and
      ((hasRay H h).and (Signed.physical H))))
  obtain ⟨r,hr,hr'⟩ := enclosed h hz
  obtain ⟨s,hs,hs'⟩ := two_sides H h
  obtain ⟨b,hb,hb'⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 ε from
    Ioo_mem_nhdsGT hε).and (outer_sign P h H)).exists
  have hbc : ContinuousAt (fun d => Signed.gap H (d,b)*P.c) v :=
    (((hall.self_of_nhds b (by rw [abs_of_pos hb.1]; exact hb.2)).1.continuousAt.comp_of_eq
      (continuousAt_id.prodMk continuousAt_const) rfl).mul continuousAt_const)
  let R := min (min r s) b
  have hR : 0 < R := lt_min (lt_min hr hs) hb.1
  have hRr : R ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hRs : R ≤ s := (min_le_left _ _).trans (min_le_right _ _)
  have hRb : R ≤ b := min_le_right _ _
  refine ⟨R,hR,?_⟩
  filter_upwards [near_good h,hall,hr',hs',hbc.eventually_const_lt hb']
    with d hg hall hsur htwo hpos heq ht
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro G ⟨hG,hsub⟩
  have hm := hsur heq G hG (hsub.trans (Metric.ball_subset_ball hRr))
  obtain ⟨x,y,hx,hy,hx',hy',hx₀,hy₀⟩ := htwo heq G hG hm (hsub.trans (Metric.ball_subset_ball hRs))
  have hsmall (t) (ht : launch d.2 t ∈ G) : |t| < b := by
    have hm := hsub ht
    rw [Metric.mem_ball,launch_dist] at hm
    exact hm.trans_le hRb
  have hyb := (abs_lt.mp (hsmall y hy')).2
  have hxy (t) (ht : t ∈ Icc x b) : |t| < ε :=
    (abs_le.mpr ⟨(abs_lt.mp (hsmall _ hx')).1.le.trans ht.1,ht.2⟩).trans_lt hb.2
  obtain ⟨t,ht',hs⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 y from Ioo_mem_nhdsGT hy).and
    ((inner_sign (hg heq) ht).filter_mono nhdsWithin_le_nhds)).exists
  have ht'' : t ∈ Icc x b := ⟨(hx.trans ht'.1).le,(ht'.2.trans hyb).le⟩
  have hh := (hall t (hxy t ht'')).2.2
  have he := hs (hh.1 heq ht'.1)
  unfold delta at he
  rw [hh.2 ht'.1 heq,mul_assoc] at he
  exact oscillation (v:=fun z => Signed.gap H (d,z))
    (fun z hz => (hall z (hxy z hz)).1.comp (analyticAt_const.prod analyticAt_id))
    (fun z hz => (hall z (hxy z hz)).2.1) (hx.trans ht'.1) ht'.2 hyb hx₀ hy₀
    (pos_of_mul_pos_right he ht'.1.le) hpos

end FourCycles.Confinement.Hopf
