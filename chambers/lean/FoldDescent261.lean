import EndpointMotion261

/-! A quadratic maximum disappears on the negative side of a
    strictly increasing one-parameter family of returns. -/
open Set Filter
open scoped Topology
noncomputable section
namespace ChamberInputs
open FourCycles FourCycles.DoubleParams

theorem local_maximum {D : ℝ → ℝ} {x : ℝ} (ha : AnalyticAt ℝ D x)
    (he : D x=0) (hd : deriv D x=0) (hc : deriv (deriv D) x < 0) :
    ∀ᶠ r in 𝓝 x, D r ≤ 0 := by
  have l := Moving.left_negative ha he hd.ge (fun _ => hc)
  have u := Deformation.right_negative ha he hd.le (fun _ => hc)
  filter_upwards [eventually_nhdsWithin_iff.mp l,eventually_nhdsWithin_iff.mp u] with r hl hu
  rcases lt_trichotomy r x with hr|rfl|hr
  · exact (hl hr).le
  · exact he.le
  · exact (hu hr).le

theorem disappears {D : Plane → ℝ} {x : ℝ} (ha : AnalyticAt ℝ D (0,x))
    (h₀ : ∀ᶠ r in 𝓝 x, D (0,r) ≤ 0) (hd : 0 < deriv (fun t => D (t,x)) 0) :
    ∀ᶠ z in 𝓝 ((0:ℝ),x), z.1 < 0 → D z < 0 := by
  have der (t r : ℝ) (h : AnalyticAt ℝ D (t,r)) :
      HasDerivAt (fun v => D (v,r)) (fderiv ℝ D (t,r) (1,0)) t :=
    h.differentiableAt.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t r))
  rw [(der 0 x ha).deriv] at hd
  have hv : ContinuousAt (fun w => fderiv ℝ D w (1,0)) (0,x) :=
    ha.fderiv.continuousAt.clm_apply continuousAt_const
  obtain ⟨W,hW,V,hV,hWV⟩ := mem_nhds_prod_iff.mp
    (ha.eventually_analyticAt.and (hv.eventually_mem (Ioi_mem_nhds hd)))
  obtain ⟨a,b,hab,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp hW
  filter_upwards [prod_mem_nhds (Ioo_mem_nhds hab.1 hab.2) (inter_mem hV h₀)]
    with z hz hneg
  obtain ⟨t,r⟩ := z
  have hh (s : ℝ) (hs : s ∈ Icc t 0) := hWV (show (s,r) ∈ W ×ˢ V from
    ⟨hi ⟨hz.1.1.trans_le hs.1,hs.2.trans_lt hab.2⟩,hz.2.1⟩)
  have hm : StrictMonoOn (fun t => D (t,r)) (Icc t 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun s hs => (der s r (hh s hs).1).continuousAt.continuousWithinAt)
    intro s hs
    obtain ⟨ha,hb⟩ := hh s (interior_subset hs)
    rw [(der s r ha).deriv]
    exact hb
  exact (hm (left_mem_Icc.mpr hneg.le) (right_mem_Icc.mpr hneg.le) hneg).trans_le hz.2.2

theorem twist_disappears {p : DoubleParams} {a : Plane} {x : ℝ}
    (he : p.field.eval a = 0) (hy : 0 < a.2) (hx : 0 < x) (hh : SelfHit p.field a x)
    (hd : deriv (rayReturn p.field a) x = 1) (hc : iteratedDeriv 2 (rayReturn p.field a) x < 0) :
    ∀ᶠ z in 𝓝 ((0:ℝ),x), z.1 < 0 → rayReturn (p.twist z.1).field a z.2 < z.2 := by
  have hh' : SelfHit (p.twist 0).field a x := by rwa [twist_zero]
  have hr := twist_ray_of_hit he hy hx hh'
  have hw := (twist_regular_ray he hr).1
  have hi := twist_increases he hy hx hh'
  have h : Confinement.HasRay p.field a x := by rwa [twist_zero] at hr
  have hP := (h.regular he).1
  let D := rayReturn p.field a - id
  have hD : D x=0 := sub_eq_zero.mpr (rayReturn_eq hx hh)
  have hD' : deriv D x=0 := (Moving.gap_derivs hP).1.trans (sub_eq_zero.mpr hd)
  have hD'' : deriv (deriv D) x < 0 := (Moving.gap_derivs hP).2.trans_lt hc
  have h₀ : ∀ᶠ r in 𝓝 x, p.twistGap a (0,r) ≤ 0 := by
    filter_upwards [local_maximum (hP.sub analyticAt_id) hD hD' hD''] with r h
    unfold twistGap
    rw [twist_zero]
    exact h
  filter_upwards [disappears hw h₀ hi] with z hz hn
  exact sub_neg.mp (hz hn)

end ChamberInputs
