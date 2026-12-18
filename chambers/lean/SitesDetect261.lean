import SitesBirth261
import SitesSign261

/-! The return equations detect all saturated small splittings,
including those with rapidly coalescing launches. -/
open Function Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Hopf
open FourCycles.Confinement (Signed ZeroTrace LyapOrder)
open FourCycles.Confinement.Hopf (Half localNest roots_birth roots_sample)
open RootsChart
variable {f : Coeff} {p : Plane} {m : ℕ} {s R : ℝ} {H : Signed (field f) p}

theorem guide_near (m : ℕ) (he : vel f p=0) :
    Tendsto (fun z : Charts m => guide z.1) (𝓝 ((f,p),0)) (𝓝 (f,p)) := by
  have ha := (guide_smooth.continuous.comp (continuous_fst (Y:=Sites m))).tendsto ((f,p),0)
  simpa [Function.comp_def,guide_self (w:=(f,p)) he] using ha

theorem solved (B : Half H) (h : ZeroTrace (field f) p) (he : vel f p=0)
    (P : LyapOrder (field f) p (2*m)) (hs : 0 < P.c*flip s m) (hr : 0 < R) :
    ∀ᶠ z : Charts m in 𝓝 ((f,p),0), z.2 ∈ ordered m → chart B m z=0 →
      Steps s 0 (guide z.1) ∧
        (m:ℕ∞) ≤ (localNest (field (guide z.1).1) (guide z.1).2 R).encard := by
  obtain ⟨L,hL,hg⟩ := roots_birth H P h ((field_eval _ _).trans he) hr
  have hi : ∀ᶠ z : Charts m in 𝓝 ((f,p),0), ∀ i, z.2 i < L := by
    apply eventually_all.mpr
    intro i
    exact ((continuous_apply i).comp continuous_snd).continuousAt.eventually_lt_const hL
  filter_upwards [chart_sign B h he P hs,chart_solves B h he m,hi,
    (guide_near m he).eventually ((params.tendsto (f,p)).eventually hg)] with z hs hh hi hg ho hz
  have heq := guide_zero z.1
  exact ⟨⟨heq,hs ho hz⟩,hg ((field_eval _ _).trans heq) _ ho.1.injective
    (fun i => ⟨ho.2 i,hi i⟩) ((hh ho).mp hz)⟩

theorem sampled (B : Half H) (h : ZeroTrace (field f) p) (he : vel f p=0)
    (V : Set (Charts m)) (hV : V ∈ 𝓝 ((f,p),0)) :
    ∃ R > (0:ℝ), ∀ᶠ w in 𝓝 (f,p), vel w.1 w.2=0 → (m:ℕ∞) ≤ (small w.1 w.2 R).encard →
      ∃ r ∈ ordered m, (w,r) ∈ V ∧ chart B m (w,r)=0 := by
  obtain ⟨A,hA,D,hD,hsub⟩ := mem_nhds_prod_iff.mp (inter_mem hV (chart_solves B h he m))
  obtain ⟨L,hL,hDL⟩ := Metric.mem_nhds_iff.mp hD
  obtain ⟨R,hR,hh⟩ := roots_sample (n:=m) H h ((field_eval _ _).trans he) hL
  refine ⟨R,hR,?_⟩
  filter_upwards [hA,(params.tendsto (f,p)).eventually hh] with w hw hh hz hk
  obtain ⟨x,hx,hx'⟩ := hh ((field_eval _ _).trans hz) hk
  have ho : x ∈ ordered m := ⟨hx,fun i => (hx' i).1.1⟩
  have hi : x ∈ D := by
    apply hDL
    rw [Metric.mem_ball,dist_pi_lt_iff hL]
    intro i
    simpa [abs_of_pos (ho.2 i)] using (hx' i).1.2
  obtain ⟨hv,hg⟩ := hsub (show (w,x) ∈ A ×ˢ D from ⟨hw,hi⟩)
  refine ⟨x,ho,hv,(hg ho).mpr ?_⟩
  change ∀ i, Signed.gap H (data (guide w),x i)=0
  rw [guide_self hz]
  exact fun i => (hx' i).2

theorem saturated_germ {S : Set Mark} (B : Half H) (h : ZeroTrace (field f) p) (he : vel f p=0)
    (P : LyapOrder (field f) p (2*m)) (hs : 0 < P.c*flip s m)
    (hrank : Surjective (fderiv ℝ (fun w => chart B m (w,0)) (f,p)))
    (hc : (f,p) ∈ closure S)
    (ha : ∃ R > (0:ℝ), ∀ᶠ w in 𝓝 (f,p), Steps s 0 w →
      (m:ℕ∞) ≤ (localNest (field w.1) w.2 R).encard → w ∈ S)
    (hb : ∀ R > (0:ℝ), ∀ᶠ w in 𝓝 (f,p), w ∈ S →
      vel w.1 w.2=0 ∧ (m:ℕ∞) ≤ (small w.1 w.2 R).encard) : PathGerm S (f,p) := by
  refine germ ((chain B h he m).smooth 1) (chart_base B h he P) hrank
    (guide_smooth.of_le le_top).contDiffAt (guide_self he) (convex_ordered m) hc ?_ ?_
  · obtain ⟨R,hR,ha⟩ := ha
    filter_upwards [(guide_near m he).eventually ha,solved B h he P hs hR] with z hz hg ho heq
    exact hz (hg ho heq).1 (hg ho heq).2
  intro V hV
  obtain ⟨R,hR,hr⟩ := sampled B h he V hV
  filter_upwards [hb R hR,hr] with w hw hr hmem
  obtain ⟨hz,hh⟩ := hw hmem
  exact ⟨guide_self hz,hr hz hh⟩

end Chambers.Hopf
