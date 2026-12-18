import Field261
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.DiscreteSubset
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp

/-!
# Equilibria in the affine chart

First rule out escape uniformly in a coefficient neighborhood using the
hypothesis on the leading pair. Then continue each simple equilibrium and
use compactness again to prove that these branches exhaust all the zeros.
-/

noncomputable section
namespace Chambers
open Filter Set
open scoped Topology

def zeros (f : Coeff) : Set Plane := {p | vel f p = 0}

namespace Zeros

private def eqn (v : Coeff × Plane) : Plane := vel v.1 v.2

private theorem smooth : ContDiff ℝ 1 eqn := by
  unfold eqn vel hom
  fun_prop

/-- Use the norm sphere solely to choose bounded representatives of the
nonzero rays. No identification of the product norm with the Euclidean
norm is needed. -/
theorem uniform_bound {f : Coeff} (h : LeadingRegular f) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ g in 𝓝 f, zeros g ⊆ Metric.closedBall 0 R := by
  have hc : Continuous (fun v : (Coeff × ℝ) × Plane => hom v.1.1 v.2 v.1.2) := by
    unfold hom
    fun_prop
  have hv : ∀ᶠ v : Coeff × ℝ in 𝓝 (f,0),
      ∀ p ∈ Metric.sphere (0 : Plane) 1, hom v.1 p v.2 ≠ 0 := by
    apply (isCompact_sphere (0 : Plane) 1).eventually_forall_of_forall_eventually
    intro p hp
    have hp' : p ≠ 0 := by rintro rfl; simp at hp
    exact hc.continuousAt.eventually_ne (h p hp')
  obtain ⟨V,hV,W,hW,hVW⟩ := mem_nhds_prod_iff.mp hv
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hW
  refine ⟨δ⁻¹,inv_pos.mpr hδ,?_⟩
  filter_upwards [hV] with g hg p hp
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra! hbig
  have hn : 0 < ‖p‖ := (inv_pos.mpr hδ).trans hbig
  let t := ‖p‖⁻¹
  have ht : 0 < t := inv_pos.mpr hn
  have htd : t < δ := by
    simpa only [inv_inv] using (inv_lt_inv₀ hn (inv_pos.mpr hδ)).mpr hbig
  have hWt : t ∈ W := hball (by simpa [Metric.mem_ball,Real.norm_eq_abs,abs_of_pos ht])
  have hs : t • p ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    exact inv_mul_cancel₀ hn.ne'
  have he := hVW (show (g,t) ∈ V ×ˢ W from ⟨hg,hWt⟩) (t • p) hs
  change hom g p 1 = 0 at hp
  apply he
  change hom g (t*p.1,t*p.2) t = 0
  simpa only [mul_one,hp,Prod.fst_zero,Prod.snd_zero,mul_zero,Prod.mk_zero_zero]
    using hom_scale g p 1 t

theorem compact {f : Coeff} (h : LeadingRegular f) : IsCompact (zeros f) := by
  obtain ⟨R,_,hR⟩ := uniform_bound h
  have hc : Continuous (vel f) := by unfold vel hom; fun_prop
  exact (isCompact_closedBall (0 : Plane) R).of_isClosed_subset
    (isClosed_eq hc continuous_const) hR.self_of_nhds

private def A (f : Coeff) (p : Plane) : ℝ := f 1 + 2*f 3*p.1 + f 4*p.2
private def B (f : Coeff) (p : Plane) : ℝ := f 2 + f 4*p.1 + 2*f 5*p.2
private def C (f : Coeff) (p : Plane) : ℝ := f 7 + 2*f 9*p.1 + f 10*p.2
private def D (f : Coeff) (p : Plane) : ℝ := f 8 + f 10*p.1 + 2*f 11*p.2

private theorem det_eq (f : Coeff) (p : Plane) :
    det f p = A f p * D f p - B f p * C f p := rfl

private theorem rate (a b c d e k x y u v : ℝ) :
    HasDerivAt (fun t : ℝ => a + b*(x+t*u) + c*(y+t*v) + d*(x+t*u)^2 +
      e*(x+t*u)*(y+t*v) + k*(y+t*v)^2)
      ((b+2*d*x+e*y)*u + (c+e*x+2*k*y)*v) 0 := by
  have X := ((hasDerivAt_id (0:ℝ)).mul_const u).const_add x
  have Y := ((hasDerivAt_id (0:ℝ)).mul_const v).const_add y
  have L := ((X.const_mul b).const_add a).add (Y.const_mul c)
  have M := (L.add ((X.pow 2).const_mul d)).add ((X.const_mul e).mul Y)
  convert! M.add ((Y.pow 2).const_mul k) using 1
  simp only [id_eq, Nat.cast_ofNat]
  ring

private theorem derivative (f : Coeff) (p v : Plane) :
    fderiv ℝ eqn (f,p) (0,v) =
      (A f p * v.1 + B f p * v.2, C f p * v.1 + D f p * v.2) := by
  have hr := ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p
  have hh := (hasDerivAt_const (0:ℝ) f).prodMk hr
  have hd := (smooth.differentiable one_ne_zero (f,p)).hasFDerivAt
  have he := hd.comp_hasDerivAt_of_eq 0 hh (by simp)
  have h₁ := rate (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) p.1 p.2 v.1 v.2
  have h₂ := rate (f 6) (f 7) (f 8) (f 9) (f 10) (f 11) p.1 p.2 v.1 v.2
  change HasDerivAt (fun t : ℝ => vel f (p + t • v)) _ _ at he
  simp only [vel,hom,one_pow,mul_one,one_smul] at he
  exact he.unique (h₁.prodMk h₂)

private def jacInv (f : Coeff) (p : Plane) : Plane →L[ℝ] Plane where
  toFun v := ((D f p * v.1 - B f p * v.2)/det f p,
              (A f p * v.2 - C f p * v.1)/det f p)
  map_add' u v := by ext <;> simp <;> ring
  map_smul' c v := by ext <;> simp <;> ring
  cont := by fun_prop

private theorem invertible {f : Coeff} {p : Plane} (h : det f p ≠ 0) :
    ((fderiv ℝ eqn (f,p)).comp (ContinuousLinearMap.inr ℝ Coeff Plane)).IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := jacInv f p)
  · apply ContinuousLinearMap.ext
    intro v
    change fderiv ℝ eqn (f,p) (0,(jacInv f p) v) = v
    rw [derivative]
    ext <;> simp [jacInv] <;> field_simp <;> rw [det_eq] <;> ring
  · apply ContinuousLinearMap.ext
    intro v
    change (jacInv f p) (fderiv ℝ eqn (f,p) (0,v)) = v
    rw [derivative]
    ext <;> simp [jacInv] <;> field_simp <;> rw [det_eq] <;> ring


/-- A branch is specified on the coefficient space. Only its germ is used. -/
structure Branch (f : Coeff) (p : Plane) (b : Coeff → Plane) : Prop where
  start : b f = p
  continuous : ContinuousAt b f
  solves : ∀ᶠ g in 𝓝 f, b g ∈ zeros g
  unique : ∀ᶠ v : Coeff × Plane in 𝓝 (f,p), v.2 ∈ zeros v.1 → b v.1 = v.2

theorem branch_exists {f : Coeff} {p : Plane} (hp : p ∈ zeros f) (hd : det f p ≠ 0) :
    ∃ b, Branch f p b := by
  have hm := smooth.contDiffAt (x := (f,p))
  have hi := invertible hd
  refine ⟨_,hm.implicitFunction_apply_self one_ne_zero hi,
    (hm.contDiffAt_implicitFunction one_ne_zero hi).continuousAt,?_,?_⟩
  · filter_upwards [hm.eventually_apply_implicitFunction one_ne_zero hi] with g hg
    exact hg.trans hp
  · filter_upwards [hm.eventually_apply_eq_iff_implicitFunction one_ne_zero hi] with v hv h0
    exact hv.mp (h0.trans hp.symm)

theorem discrete {f : Coeff} (h : SimpleZeros f) : IsDiscrete (zeros f) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro p hp
  obtain ⟨b,hb⟩ := branch_exists hp (h p hp)
  obtain ⟨V,hV,W,hW,hVW⟩ := mem_nhds_prod_iff.mp hb.unique
  refine ⟨interior W,isOpen_interior,?_⟩
  apply Subset.antisymm
  · rintro q ⟨hq,h0⟩
    have he := hVW (show (f,q) ∈ V ×ˢ W from ⟨mem_of_mem_nhds hV,interior_subset hq⟩) h0
    exact mem_singleton_iff.mpr (he.symm.trans hb.start)
  · exact singleton_subset_iff.mpr ⟨mem_interior_iff_mem_nhds.mpr hW,hp⟩

theorem finite {f : Coeff} (hl : LeadingRegular f) (hs : SimpleZeros f) :
    (zeros f).Finite := (compact hl).finite (discrete hs)

/-- A single collection of branches works throughout a neighborhood of
the original coefficients. Surjectivity follows from the uniform bound
and a finite-subcover argument. -/
theorem exists_bijections {f : Coeff} (hl : LeadingRegular f) (hs : SimpleZeros f) :
    ∃ b : Plane → Coeff → Plane, (∀ p ∈ zeros f, Branch f p (b p)) ∧
      ∀ᶠ g in 𝓝 f, BijOn (fun p => b p g) (zeros f) (zeros g) := by
  classical
  have hb₀ : ∀ p : Plane, ∃ c : Coeff → Plane, p ∈ zeros f → Branch f p c := by
    intro p
    by_cases hp : p ∈ zeros f
    · obtain ⟨c,hc⟩ := branch_exists hp (hs p hp)
      exact ⟨c,fun _ => hc⟩
    · exact ⟨fun _ => p,fun h => (hp h).elim⟩
  choose b hb using hb₀
  refine ⟨b,hb,?_⟩
  have hf := finite hl hs
  have hmap : ∀ᶠ g in 𝓝 f, ∀ p ∈ zeros f, b p g ∈ zeros g :=
    hf.eventually_all.mpr fun p hp => (hb p hp).solves
  have hinj : ∀ᶠ g in 𝓝 f, ∀ p ∈ zeros f, ∀ q ∈ zeros f, b p g = b q g → p = q := by
    apply hf.eventually_all.mpr
    intro p hp
    apply hf.eventually_all.mpr
    intro q hq
    by_cases he : p = q
    · exact Eventually.of_forall fun _ _ => he
    have bp := hb p hp
    have bq := hb q hq
    have he' : b p f - b q f ≠ 0 := sub_ne_zero.mpr (by simpa [bp.start,bq.start])
    filter_upwards [(bp.continuous.sub bq.continuous).eventually_ne he'] with g hg hh
    exact (hg (sub_eq_zero.mpr hh)).elim
  obtain ⟨R,_,hR⟩ := uniform_bound hl
  have hc : ∀ᶠ g in 𝓝 f, ∀ q ∈ Metric.closedBall (0 : Plane) R,
      q ∈ zeros g → ∃ p ∈ zeros f, b p g = q := by
    apply (isCompact_closedBall (0 : Plane) R).eventually_forall_of_forall_eventually
    intro p _
    by_cases hp : p ∈ zeros f
    · filter_upwards [(hb p hp).unique] with v hv hq
      exact ⟨p,hp,hv hq⟩
    · have h₀ : eqn (f,p) ≠ 0 := hp
      filter_upwards [smooth.continuous.continuousAt.eventually_ne h₀] with v hv hq
      exact (hv hq).elim
  filter_upwards [hmap,hinj,hR,hc] with g h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,fun q hq => h₄ q (h₃ hq) hq⟩

theorem ncard_persists {f : Coeff} (hl : LeadingRegular f) (hs : SimpleZeros f) :
    ∀ᶠ g in 𝓝 f, (zeros g).ncard = (zeros f).ncard := by
  obtain ⟨_,_,hb⟩ := exists_bijections hl hs
  exact hb.mono fun _ h => h.ncard_eq.symm


/-- Count any kind of zero whose defining predicate is locally constant
at the zeros of the base field. -/
theorem ncard_of_test {f : Coeff} (hl : LeadingRegular f) (hs : SimpleZeros f)
    (T : Coeff → Plane → Prop)
    (hT : ∀ p ∈ zeros f, ∀ᶠ v : Coeff × Plane in 𝓝 (f,p), T v.1 v.2 ↔ T f p) :
    ∀ᶠ g in 𝓝 f, {p ∈ zeros g | T g p}.ncard = {p ∈ zeros f | T f p}.ncard := by
  obtain ⟨b,hb,hbij⟩ := exists_bijections hl hs
  have ht : ∀ᶠ g in 𝓝 f, ∀ p ∈ zeros f, T g (b p g) ↔ T f p := by
    apply (finite hl hs).eventually_all.mpr
    intro p hp
    have hb' := (hb p hp).continuous.tendsto
    rw [(hb p hp).start] at hb'
    exact (tendsto_id.prodMk_nhds hb').eventually (hT p hp)
  filter_upwards [hbij,ht] with g hg ht'
  have h : BijOn (fun p => b p g) {p ∈ zeros f | T f p} {p ∈ zeros g | T g p} := by
    refine ⟨?_,?_,?_⟩
    · rintro p ⟨hp,hp'⟩
      exact ⟨hg.1 hp,(ht' p hp).mpr hp'⟩
    · rintro p hp q hq he
      exact hg.2.1 hp.1 hq.1 he
    · rintro q ⟨hq,hq'⟩
      obtain ⟨p,hp,rfl⟩ := hg.2.2 hq
      exact ⟨p,⟨hp,(ht' p hp).mp hq'⟩,rfl⟩
  exact h.ncard_eq.symm

def saddles (f : Coeff) : Set Plane := {p ∈ zeros f | det f p < 0}
def sources (f : Coeff) : Set Plane := {p ∈ zeros f | 0 < det f p ∧ 0 < tr f p}
def sinks (f : Coeff) : Set Plane := {p ∈ zeros f | 0 < det f p ∧ tr f p < 0}

theorem det_continuous : Continuous (fun v : Coeff × Plane => det v.1 v.2) := by
  unfold det
  fun_prop

theorem tr_continuous : Continuous (fun v : Coeff × Plane => tr v.1 v.2) := by
  unfold tr
  fun_prop

private lemma signs {f : Coeff} {p : Plane} (S : Coeff → Plane → ℝ)
    (hc : Continuous (fun v : Coeff × Plane => S v.1 v.2)) (hne : S f p ≠ 0) :
    ∀ᶠ v : Coeff × Plane in 𝓝 (f,p),
      (S v.1 v.2 < 0 ↔ S f p < 0) ∧ (0 < S v.1 v.2 ↔ 0 < S f p) := by
  rcases lt_or_gt_of_ne hne with h | h
  · filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h] with v hv
    exact ⟨iff_of_true hv h,iff_of_false (not_lt.mpr hv.le) (not_lt.mpr h.le)⟩
  · filter_upwards [continuousAt_const.eventually_lt hc.continuousAt h] with v hv
    exact ⟨iff_of_false (not_lt.mpr hv.le) (not_lt.mpr h.le),iff_of_true hv h⟩

theorem saddles_persist {f : Coeff} (hl : LeadingRegular f) (hs : SimpleZeros f) :
    ∀ᶠ g in 𝓝 f, (saddles g).ncard = (saddles f).ncard := by
  exact ncard_of_test hl hs (fun g p => det g p < 0) fun p hp =>
    (signs det det_continuous (hs p hp)).mono fun _ h => h.1

private lemma source_sink_signs {f : Coeff} {p : Plane} (hd : det f p ≠ 0)
    (ht : 0 < det f p → tr f p ≠ 0) :
    ∀ᶠ v : Coeff × Plane in 𝓝 (f,p),
      ((0 < det v.1 v.2 ∧ 0 < tr v.1 v.2) ↔ (0 < det f p ∧ 0 < tr f p)) ∧
      ((0 < det v.1 v.2 ∧ tr v.1 v.2 < 0) ↔ (0 < det f p ∧ tr f p < 0)) := by
  by_cases h : 0 < det f p
  · filter_upwards [signs det det_continuous hd,signs tr tr_continuous (ht h)] with v h₁ h₂
    exact ⟨and_congr h₁.2 h₂.2,and_congr h₁.2 h₂.1⟩
  · filter_upwards [signs det det_continuous hd] with v h₁
    simp [h,h₁.2.not.mpr h]

theorem sources_persist {f : Coeff} (hl : LeadingRegular f) (hs : SimpleZeros f)
    (ht : ∀ p ∈ zeros f, 0 < det f p → tr f p ≠ 0) :
    ∀ᶠ g in 𝓝 f, (sources g).ncard = (sources f).ncard :=
  ncard_of_test hl hs (fun g p => 0 < det g p ∧ 0 < tr g p) fun p hp =>
    (source_sink_signs (hs p hp) (ht p hp)).mono fun _ h => h.1

theorem sinks_persist {f : Coeff} (hl : LeadingRegular f) (hs : SimpleZeros f)
    (ht : ∀ p ∈ zeros f, 0 < det f p → tr f p ≠ 0) :
    ∀ᶠ g in 𝓝 f, (sinks g).ncard = (sinks f).ncard :=
  ncard_of_test hl hs (fun g p => 0 < det g p ∧ tr g p < 0) fun p hp =>
    (source_sink_signs (hs p hp) (ht p hp)).mono fun _ h => h.2

def counts (f : Coeff) : ℕ × ℕ × ℕ :=
  ((saddles f).ncard,(sources f).ncard,(sinks f).ncard)

theorem counts_persist {f : Coeff} (hl : LeadingRegular f) (hs : SimpleZeros f)
    (ht : ∀ p ∈ zeros f, 0 < det f p → tr f p ≠ 0) :
    ∀ᶠ g in 𝓝 f, counts g = counts f := by
  filter_upwards [saddles_persist hl hs,sources_persist hl hs ht,sinks_persist hl hs ht]
    with g h₁ h₂ h₃
  simp [counts,h₁,h₂,h₃]

end Zeros
end Chambers
