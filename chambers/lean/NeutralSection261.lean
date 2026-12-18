import NeutralPeriod261
import NeutralCritical261
import FourCycles.HyperbolicSection

/-! Neutral orbits of bounded period in a neighborhood of
a given neutral orbit along the constant-vector unfolding. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace FourCycles.Retention
variable {F : Field} {Γ : Orbit}

def driftField (F : Field) := perturb F (Affine.const 1)
theorem drift_zero (F : Field) : driftField F 0=F := perturb_zero _ _
theorem drift_cont (F : Field) : Continuous (fun t => Flow.coefficients (driftField F t)) :=
  (perturb_smooth F _).continuous

namespace Section
variable (S : Section F Γ)

theorem unique_drift (hp : F.PeriodicOrbit Γ) (hn : ∃ z, F.trace z≠0) (hv : ¬F.hyperbolic Γ) :
    ∀ᶠ x : (ℝ × ℝ) × ℝ in 𝓝 ((0,S.T),0),
      ∀ G, (driftField F x.1.1).PeriodicOrbit G → ¬(driftField F x.1.1).hyperbolic G →
        ∀ z, (driftField F x.1.1).Solution z → Periodic z x.1.2 → G ⊆ range z →
        S.B.point x.2 ∈ G → x.1.1=0 := by
  have hd : deriv (S.P (Flow.coefficients F)) 0=1 := by
    by_contra hh;exact hv ⟨_,_,S.return_at hp,hh⟩
  let X := driftField F
  let D := S.family X
  have hz : D (0,0)=0 := by simpa [D,family,input,X,origin,drift_zero] using S.disp_origin
  have hD : AnalyticAt ℝ D (0,0) := S.analytic_family (drift_zero _) (perturb_smooth _ _)
  have ha := Chambers.Unfold.only_zero hD hz (S.active_rate hp hn hd)
  let L := fun x : (ℝ × ℝ) × ℝ => (x.2,x.1.1)
  let M := fun x : (ℝ × ℝ) × ℝ => (Flow.coefficients (X x.1.1),x.2)
  let o : (ℝ × ℝ) × ℝ := ((0,S.T),0)
  have hl : Tendsto L (𝓝 o) (𝓝 (0,0)) := (continuous_snd.prodMk continuous_fst.fst).tendsto o
  have hm : Tendsto M (𝓝 o) (𝓝 (origin F)) := by
    have he : M o=origin F := by simp [M,o,X,origin,drift_zero]
    rw [←he];exact (((drift_cont F).comp continuous_fst.fst).prodMk continuous_snd).tendsto o
  filter_upwards [hl.eventually ha,(hm.prodMk_nhds (continuous_fst.snd.tendsto o)).eventually S.period_root,
    hm.eventually (S.near_cycle isOpen_univ (subset_univ _) (S.positive hp))]
    with x ha hh hc G hg hng z hsol hper hsub hx
  have he : D (L x)=0 := hh z hsol hper (hsub hx)
  apply ha he
  by_contra hn
  obtain ⟨J,hj,hJ,_,hsec⟩ := hc he hn
  have ht : S.B.point x.2 ∈ J := (show S.B.point x.2 ∈ J ∩ S.B.sectionSet S.d by rw [hsec];rfl).1
  have he := hg.eq_of_mem hj.1 hx ht
  exact hng (he.symm ▸ hJ)

theorem drift_near (hp : F.PeriodicOrbit Γ) (hn : ∃ z, F.trace z≠0) (hv : ¬F.hyperbolic Γ)
    {p : Plane} (hx : p ∈ Γ) :
    ∀ᶠ x : (ℝ × ℝ) × Plane in 𝓝 ((0,S.T),p),
      ∀ G, (driftField F x.1.1).PeriodicOrbit G → ¬(driftField F x.1.1).hyperbolic G →
        ∀ z, (driftField F x.1.1).Solution z → Periodic z x.1.2 → G ⊆ range z → x.2 ∈ G → x.1.1=0 := by
  obtain ⟨A,hA,K,hK,h⟩ := mem_nhds_prod_iff.mp (S.unique_drift hp hn hv)
  obtain ⟨a,b,hab,hb⟩ := mem_nhds_iff_exists_Ioo_subset.mp hK
  obtain ⟨W,hW,hsub,hw⟩ := Chambers.Capture.hit_section S hp hab
  let o : (ℝ × ℝ) × Plane := ((0,S.T),p)
  have hD : Tendsto (fun x : (ℝ × ℝ) × Plane => Flow.coefficients (driftField F x.1.1))
      (𝓝 o) (𝓝 (Flow.coefficients F)) := by
    have hc := ((drift_cont F).comp continuous_fst.fst).tendsto o
    simpa [o,drift_zero,comp_def] using hc
  filter_upwards [hD.eventually hw,(continuous_fst.tendsto o).eventually hA,
    (continuous_snd.tendsto o).eventually (hW.mem_nhds (hsub hx))] with x hw hA hW G hg hng z hz ht hs hx
  obtain ⟨_,hk,r,hr,rfl⟩ := hw _ hg ⟨_,hx,hW⟩
  exact h (show (x.1,r) ∈ A ×ˢ K from ⟨hA,hb hr⟩) G hg hng z hz ht hs hk

end Section
end FourCycles.Retention
