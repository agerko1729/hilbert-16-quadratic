import BandBirth261
import WeakRows261

/-! Successive perturbations of a weak focus. At each step we only
need a lower-order obstruction of opposite sign arbitrarily close
on the previous degeneracy locus. Strict test values selected on
earlier steps persist at all later steps. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Hopf
open FourCycles.Confinement (LyapOrder ZeroTrace Signed prod_radius)
open FourCycles.Confinement.Hopf (Bands outer_sign inner_sign near_good localNest band_birth)
open Chambers.Affine
abbrev Mark := Coeff × Plane
variable {f : Coeff} {p : Plane} {n : ℕ} {w : Mark} {s L : ℝ}

def flip (s : ℝ) : ℕ → ℝ
  | 0 => s
  | n+1 => -(flip s n)

/-- These are local algebraic access conditions. Step zero is
trace detuning. All subsequent steps have zero trace. -/
def Steps (s : ℝ) : ℕ → Mark → Prop
  | 0,w => vel w.1 w.2 = 0 ∧ 0 < tr w.1 w.2*s
  | n+1,w => vel w.1 w.2 = 0 ∧ ZeroTrace (field w.1) w.2 ∧
      ∃ P : LyapOrder (field w.1) w.2 (2*(n+1)), 0 < P.c * flip s (n+1) ∧
        ∃ᶠ y in 𝓝 w, Steps s n y

def displacement (w : Mark) := FourCycles.Confinement.delta (field w.1) w.2

theorem stable_test (P : LyapOrder (field f) p n) (h : ZeroTrace (field f) p)
    (hs : 0 < P.c*s) (hL : 0 < L) :
    ∃ r ∈ Ioo 0 L, ∀ᶠ w : Mark in 𝓝 (f,p), vel w.1 w.2 = 0 → 0 < displacement w r*s := by
  obtain ⟨H⟩ := h.sectionFlow
  let v := (FourCycles.Flow.coefficients (field f),p)
  have ha := Signed.gap_analytic H
  obtain ⟨ε,hε,hh⟩ := prod_radius (ha.eventually_analyticAt.and (Signed.physical H))
  obtain ⟨r,hr,he⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 (min ε L) from
    Ioo_mem_nhdsGT (lt_min hε hL)).and (outer_sign P h H)).exists
  have hb : |r| < ε := by rw [abs_of_pos hr.1]; exact (lt_min_iff.mp hr.2).1
  have hc : ContinuousAt (fun d => Signed.gap H (d,r)*P.c) v :=
    (((hh.self_of_nhds r hb).1.continuousAt.comp_of_eq
      (continuousAt_id.prodMk continuousAt_const) rfl).mul continuousAt_const)
  refine ⟨r,⟨hr.1,(lt_min_iff.mp hr.2).2⟩,?_⟩
  filter_upwards [(params.tendsto (f,p)).eventually (hh.and (hc.eventually_const_lt he))]
    with w hw hz
  have heq : displacement w r = r * Signed.gap H
      ((FourCycles.Flow.coefficients (field w.1),w.2),r) :=
    (hw.1 _ hb).2 hr.1 ((field_eval _ _).trans hz)
  rw [heq,mul_assoc]
  apply mul_pos hr.1
  rcases mul_pos_iff.mp hs with h'|h'
  · exact mul_pos (pos_of_mul_pos_left hw.2 h'.1.le) h'.2
  exact mul_pos_of_neg_of_neg (neg_of_mul_pos_left hw.2 h'.1.le) h'.2

theorem Steps.tests (h : Steps s n w) (hL : 0 < L) :
    ∃ᶠ y in 𝓝 w, Steps s 0 y ∧ (y.2 ∈ (field y.1).good →
      (∀ x ∈ Ioo 0 L, FourCycles.Confinement.HasRay (field y.1) y.2 x) →
      ∃ r < L, Bands (displacement y) n (flip s n) r) := by
  induction n generalizing w L with
  | zero =>
    intro hn
    apply hn.self_of_nhds
    refine ⟨h,fun hg hr => ?_⟩
    have ht : 0 < (field w.1).trace w.2 * s := by rw [field_trace]; exact h.2
    obtain ⟨r,hb,hv⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 L from
      Ioo_mem_nhdsGT hL).and ((inner_sign hg ht).filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨r,hb.2,Bands.start hb.1 (hv (hr _ hb))⟩
  | succ n ih =>
    obtain ⟨_,hz,P,hs,hh⟩ := h
    obtain ⟨r,hr,ht⟩ := stable_test P hz hs hL
    intro hn
    obtain ⟨V,hsub,ho,hv⟩ := mem_nhds_iff.mp (hn.and ht)
    obtain ⟨y,hy,hy'⟩ := (hh.and_eventually (ho.mem_nhds hv)).exists
    obtain ⟨z,⟨heq,hb⟩,hm⟩ := ((ih hy hr.1).and_eventually (ho.mem_nhds hy')).exists
    apply (hsub hm).1
    refine ⟨heq,fun hg hR => ?_⟩
    obtain ⟨t,ht,hB⟩ := hb hg (fun x hx => hR _ ⟨hx.1,hx.2.trans hr.2⟩)
    exact ⟨r,hr.2,hB.next ht ((hsub hm).2 heq.1)⟩

theorem Steps.splitting (h : Steps s (n+1) w) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ y in 𝓝 w, Steps s 0 y ∧ (↑(n+1):ℕ∞) ≤ (localNest (field y.1) y.2 ε).encard := by
  have h' := h
  obtain ⟨hz,ht,P,_,_⟩ := h'
  obtain ⟨L,hL,hb⟩ := band_birth P ht ((field_eval _ _).trans hz) hε
  have hd := (params.tendsto w).eventually (hb.and (near_good ht))
  refine ((h.tests hL).and_eventually hd).mono ?_
  rintro y ⟨⟨he,hB⟩,ha,hg⟩
  have heq := (field_eval _ _).trans he.1
  obtain ⟨r,hr,hA⟩ := hB (hg heq) (ha heq).1
  exact ⟨he,(ha heq).2 _ hr _ hA⟩

end Chambers.Hopf
