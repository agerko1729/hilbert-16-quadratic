import SitesTrace261
open Function Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Hopf
open FourCycles.Confinement FourCycles.Confinement.Hopf
open FourCycles.Focus.General (D4 F4 mode order)
variable {f:Coeff} {p:Plane}
private theorem three_roots {v : ℝ → ℝ} {x y : ℝ}
    (ha : AnalyticOnNhd ℝ v (Icc x y)) (hd : ∀ r ∈ Icc x y, iteratedDeriv 2 v r ≠ 0)
    (h₁ : x < 0) (h₂ : 0 < y) (hx : v x = 0) (hy : v y = 0) (hh:v 0=0):False:=by
  obtain ⟨u,hu,heu⟩:=exists_deriv_eq_zero h₁ (ha.continuousOn.mono (Icc_subset_Icc le_rfl h₂.le)) (hx.trans hh.symm)
  obtain ⟨w,hw,hew⟩:=exists_deriv_eq_zero h₂ (ha.continuousOn.mono (Icc_subset_Icc h₁.le le_rfl)) (hh.trans hy.symm)
  have hv' : ContinuousOn (deriv v) (Icc x y) := fun z hz =>
    (ha z hz).deriv.continuousAt.continuousWithinAt
  have hsub : Icc u w ⊆ Icc x y := Icc_subset_Icc hu.1.le hw.2.le
  obtain ⟨r,hr,he⟩ := exists_deriv_eq_zero (hu.2.trans hw.1) (hv'.mono hsub) (heu.trans hew.symm)
  exact hd r (hsub (Ioo_subset_Icc_self hr)) (by simpa [iteratedDeriv_succ] using he)
theorem weak_near (hz : vel f p=0) (ht:tr f p=0) (hd:0<det f p) (hn:first f p≠0):
    ∃ R > (0:ℝ), ∀ᶠ w in 𝓝 (f,p),vel w.1 w.2=0 → tr w.1 w.2=0 → Chambers.Hopf.small w.1 w.2 R = ∅ := by
  have h:=zeroTrace ht hd
  let A:=mode (field f) p
  have hn': D4 A≠0:=right_ne_zero_of_mul hn
  let P:LyapOrder (field f) p 2:=order h (F4 A) hn'
  obtain ⟨H⟩ := h.sectionFlow
  let v := (FourCycles.Flow.coefficients (field f),p)
  have ha := Signed.gap_analytic H
  have hn : radialJet (Signed.gap H) 2 (v,0) ≠ 0 :=
    ith_nonzero (LyapOrder.analytic H) (P.order h H)
  obtain ⟨ε,hε,hall⟩ := prod_radius (ha.eventually_analyticAt.and
    ((radialJet_analytic 2 ha).continuousAt.eventually_ne hn))
  obtain ⟨r,hr,hr'⟩ := enclosed h ((field_eval _ _).trans hz)
  obtain ⟨s,hs,hs'⟩ := two_sides H h
  let R := min (min r s) ε
  have hRr : R ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hRs : R ≤ s := (min_le_left _ _).trans (min_le_right _ _)
  have hRb : R ≤ ε := min_le_right _ _
  refine ⟨R,lt_min (lt_min hr hs) hε,?_⟩
  have hv:=params.tendsto (f,p)
  filter_upwards [hv.eventually hall,hv.eventually hr',hv.eventually hs',gap_zero H h] with w hall hsur htwo hpos heq ht
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro G ⟨hG,hsub⟩
  have h₀:Signed.gap H (rad w)=0:=by rw [(hpos heq).2,ht];simp
  have he:=(field_eval _ _).trans heq
  have hm := hsur he G hG (hsub.trans (Metric.ball_subset_ball hRr))
  obtain ⟨x,y,hx,hy,hx',hy',hx₀,hy₀⟩ := htwo he G hG hm (hsub.trans (Metric.ball_subset_ball hRs))
  have hsmall (t) (ht : FourCycles.launch w.2 t ∈ G) : |t| < ε := by
    have hm := hsub ht
    rw [Metric.mem_ball,launch_dist] at hm
    exact hm.trans_le hRb
  have hxy (t) (ht : t ∈ Icc x y) : |t| < ε :=
    abs_lt.mpr ⟨(abs_lt.mp (hsmall _ hx')).1.trans_le ht.1,ht.2.trans_lt (abs_lt.mp (hsmall _ hy')).2⟩
  exact three_roots (v:=fun z => Signed.gap H ((FourCycles.Flow.coefficients (field w.1),w.2),z))
    (fun z hz => (hall z (hxy z hz)).1.comp (analyticAt_const.prod analyticAt_id))
    (fun z hz => (hall z (hxy z hz)).2) hx hy hx₀ hy₀ h₀
end Chambers.Hopf