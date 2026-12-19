import SkiesDriftSection261
import NeutralCountable261

/-! Local uniqueness of a singular parameter and countability,
as in NeutralSection and NeutralCountable. -/
open Set Filter Function TopologicalSpace
open scoped Topology
noncomputable section
namespace FourCycles.Retention.Horizontal
open FourCycles.Retention.Section
variable {F:Field} {Γ:Orbit}
section
variable (S:Section F Γ) {q:ℝ} (hq:Clear F q)
include hq


theorem unique_drift (hp : F.PeriodicOrbit Γ) (hn : ∃ z, F.trace z≠0) (hv : ¬F.hyperbolic Γ) :
    ∀ᶠ x : (ℝ × ℝ) × ℝ in 𝓝 ((0,S.T),0),
      ∀ G, (perturb F q x.1.1).PeriodicOrbit G → ¬(perturb F q x.1.1).hyperbolic G →
        ∀ z, (perturb F q x.1.1).Solution z → Periodic z x.1.2 → G ⊆ range z →
        S.B.point x.2 ∈ G → x.1.1=0 := by
  have hd : deriv (S.P (Flow.coefficients F)) 0=1 := by
    by_contra hh;exact hv ⟨_,_,S.return_at hp,hh⟩
  let X := perturb F q
  let D := S.family X
  have hz : D (0,0)=0 := by simpa [D,family,input,X,origin,perturb_zero] using S.disp_origin
  have hD : AnalyticAt ℝ D (0,0) := S.analytic_family (perturb_zero _ _) (perturb_smooth _ _)
  have ha := Chambers.Unfold.only_zero hD hz (active_rate S hq hp hn hd)
  let L := fun x : (ℝ × ℝ) × ℝ => (x.2,x.1.1)
  let M := fun x : (ℝ × ℝ) × ℝ => (Flow.coefficients (X x.1.1),x.2)
  let o : (ℝ × ℝ) × ℝ := ((0,S.T),0)
  have hl : Tendsto L (𝓝 o) (𝓝 (0,0)) := (continuous_snd.prodMk continuous_fst.fst).tendsto o
  have hm : Tendsto M (𝓝 o) (𝓝 (origin F)) := by
    have he : M o=origin F := by simp [M,o,X,origin,perturb_zero]
    rw [←he];exact ((((perturb_smooth F q).continuous).comp continuous_fst.fst).prodMk continuous_snd).tendsto o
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
      ∀ G, (perturb F q x.1.1).PeriodicOrbit G → ¬(perturb F q x.1.1).hyperbolic G →
        ∀ z, (perturb F q x.1.1).Solution z → Periodic z x.1.2 → G ⊆ range z → x.2 ∈ G → x.1.1=0 := by
  obtain ⟨A,hA,K,hK,h⟩ := mem_nhds_prod_iff.mp (unique_drift S hq hp hn hv)
  obtain ⟨a,b,hab,hb⟩ := mem_nhds_iff_exists_Ioo_subset.mp hK
  obtain ⟨W,hW,hsub,hw⟩ := Chambers.Capture.hit_section S hp hab
  let o : (ℝ × ℝ) × Plane := ((0,S.T),p)
  have hD : Tendsto (fun x : (ℝ × ℝ) × Plane => Flow.coefficients (perturb F q x.1.1))
      (𝓝 o) (𝓝 (Flow.coefficients F)) := by
    have hc := (((perturb_smooth F q).continuous).comp continuous_fst.fst).tendsto o
    simpa [o,perturb_zero,comp_def] using hc
  filter_upwards [hD.eventually hw,(continuous_fst.tendsto o).eventually hA,
    (continuous_snd.tendsto o).eventually (hW.mem_nhds (hsub hx))] with x hw hA hW G hg hng z hz ht hs hx
  obtain ⟨_,hk,r,hr,rfl⟩ := hw _ hg ⟨_,hx,hW⟩
  exact h (show (x.1,r) ∈ A ×ˢ K from ⟨hA,hb hr⟩) G hg hng z hz ht hs hk


end
def singularTriples (F : Field) (q:ℝ) : Set ((ℝ × ℝ) × Plane) :=
  {x | ∃ G, (perturb F q x.1.1).PeriodicOrbit G ∧ ¬(perturb F q x.1.1).hyperbolic G ∧
    x.2 ∈ G ∧ ∃ S : Section (perturb F q x.1.1) G, S.T=x.1.2}

theorem drift_local {q:ℝ} (hq:Clear F q) (hn : ∃ r, F.trace r≠0) {x : (ℝ × ℝ) × Plane} (hx : x ∈ singularTriples F q) :
    ∀ᶠ y in 𝓝 x, y ∈ singularTriples F q → y.1.1=x.1.1 := by
  obtain ⟨G,hG,hg,hp,S,ht⟩ := hx
  have ha : ∃ r, (perturb F q x.1.1).trace r≠0 := by simpa only [trace_fixed] using hn
  let H := fun w : (ℝ × ℝ) × Plane => ((w.1.1-x.1.1,w.1.2),w.2)
  have he : H x=((0,S.T),x.2) := by simp [H,ht]
  have hc : Continuous H := by unfold H;fun_prop
  have hu := drift_near S (hq.fixed _) hG ha hg hp
  rw [←he] at hu
  filter_upwards [(hc.tendsto x).eventually hu] with y hy hh
  obtain ⟨J,hJ,hj,hp,R,hr⟩ := hh
  obtain ⟨z,hz,ht,hsub⟩ := R.realizes
  rw [hr] at ht
  have he : perturb (perturb F q x.1.1) q (H y).1.1=perturb F q y.1.1 := by
    rw [sum,show x.1.1+(H y).1.1=y.1.1 by unfold H;ring]
  rw [he] at hy
  exact sub_eq_zero.mp (hy J hJ hj z hz ht hsub hp)

def singularTimes (F : Field) (q:ℝ) : Set ℝ :=
  {t | ∃ G, (perturb F q t).PeriodicOrbit G ∧ ¬(perturb F q t).hyperbolic G}

theorem drift_countable {q:ℝ} (hq:Clear F q) (hn : ∃ r, F.trace r≠0) : (singularTimes F q).Countable := by
  let S := singularTriples F q
  let P := fun x : (ℝ × ℝ) × Plane => x.1.1
  let A := fun x => {y | P y=P x}
  have ha : ∀ x ∈ S, A x ∈ 𝓝[S] x := by
    intro x hx
    exact eventually_nhdsWithin_iff.mpr (drift_local hq hn hx)
  obtain ⟨Q,_,hc,hsub⟩ := countable_cover_nhdsWithin ha
  apply (hc.image P).mono
  rintro t ⟨G,hG,hn⟩
  obtain ⟨R⟩ := section_exists hG
  have hmem : ((t,R.T),R.B.pt) ∈ S := ⟨G,hG,hn,R.pt_mem,R,rfl⟩
  obtain ⟨q,hq,he⟩ := mem_iUnion₂.mp (hsub hmem)
  exact ⟨q,hq,he.symm⟩


end FourCycles.Retention.Horizontal