import Projection261
import Crossing261
import Zeros261
import Mathlib.Topology.Algebra.Order.Field

/-!
# Index sum without a degree integral

At a generic coefficient vector, split the real line at the unique
pole of the projection. The eliminant is positive there and has
the sign of the leading resultant at both distant ends. Its simple
roots therefore determine a signed count on each half. The Jacobian
weight reversing at the pole turns this pair into the finite index.
Persistence extends the formula to all regular coefficients.
-/

open Set Filter
open scoped Topology
namespace Chambers.Projection
noncomputable section
open Crossing

private def reverse (f : Coeff) (t : ℝ) : ℝ :=
  Binary.resultant (f 3) (f 1*t+f 4) (f 0*t^2+f 2*t+f 5)
    (f 9) (f 7*t+f 10) (f 6*t^2+f 8*t+f 11)

private theorem reverse_at (f : Coeff) : reverse f 0 = leadResultant f := by
  simp [reverse,leadResultant]

private theorem reverse_eq (f : Coeff) (t : ℝ) (h : t ≠ 0) :
    eliminant f t = t^4 * reverse f t⁻¹ := by
  unfold eliminant l k m b c e r reverse Binary.resultant
  field_simp

private theorem far {L : Filter ℝ} (hL : Tendsto (fun t : ℝ => t⁻¹) L (𝓝 0))
    (hn : ∀ᶠ t in L, t ≠ 0) {f : Coeff} (h : Usable f) :
    ∀ᶠ t in L, on (eliminant f t) = on (leadResultant f) := by
  have hc : Continuous (reverse f) := by unfold reverse Binary.resultant; fun_prop
  have h0 : ∀ᶠ t in 𝓝 (0:ℝ), (0 < reverse f t ↔ 0 < leadResultant f) := by
    rcases lt_or_gt_of_ne h.res with hh|hh
    · have he : reverse f 0 < 0 := by rwa [reverse_at]
      filter_upwards [hc.continuousAt.eventually_lt continuousAt_const he] with t ht
      exact iff_of_false ht.not_gt hh.not_gt
    · have he : 0 < reverse f 0 := by rwa [reverse_at]
      filter_upwards [continuousAt_const.eventually_lt hc.continuousAt he] with t ht
      exact iff_of_true ht hh
  filter_upwards [hn,hL.eventually h0] with t ht he
  have htp : 0 < t^4 := by positivity
  simp only [on,reverse_eq f t ht,mul_pos_iff_of_pos_left htp,he]

private theorem slope_sign (f : Coeff) (h : leadResultant f < 0) :
    Binary.orient (f 3) (f 4) (f 5) (f 9) (f 10) (f 11) < 0 ↔ slope f < 0 := by
  let m := f 4*f 11 - f 5*f 10
  have hkm : 0 < slope f * m := by
    have he : leadResultant f = (f 3*f 11 - f 5*f 9)^2 - slope f * m := by
      unfold leadResultant Binary.resultant slope m
      ring
    rw [he] at h
    exact (sq_nonneg _).trans_lt (sub_neg.mp h)
  rw [show Binary.orient (f 3) (f 4) (f 5) (f 9) (f 10) (f 11) = slope f + m by
    unfold Binary.orient slope m
    ring]
  rcases mul_pos_iff.mp hkm with hh|hh
  · exact iff_of_false (add_pos hh.1 hh.2).not_gt hh.1.not_gt
  · exact iff_of_true (add_neg hh.1 hh.2) hh.1

private theorem sign_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : sign (x*y) = sign x * sign y := by
  rcases lt_or_gt_of_ne hx with hx|hx <;> rcases lt_or_gt_of_ne hy with hy|hy
  · simp [sign,hx.not_gt,hy.not_gt,mul_pos_of_neg_of_neg hx hy]
  · simp [sign,hx.not_gt,hy,(mul_neg_of_neg_of_pos hx hy).not_gt]
  · simp [sign,hx,hy.not_gt,(mul_neg_of_pos_of_neg hx hy).not_gt]
  · simp [sign,hx,hy,mul_pos hx hy]

private def dir (f : Coeff) (p : Plane) : ℝ := - k f p.2 * det f p

private theorem individual {f : Coeff} (h : Usable f) (hg : SimpleZeros f)
    {p : Plane} (hp : vel f p = 0) {u : ℝ} (hu : p.2 < u) :
    sign (det f p) = sign (slope f) *
      (2 * jump p.2 (dir f p) (pole f) - jump p.2 (dir f p) u) := by
  have he : dir f p = slope f * (pole f-p.2) * det f p := by rw [dir,k_eq h]; ring
  have hn : pole f ≠ p.2 := by
    intro ht
    have hi := at_pole h
    rw [ht,project hp] at hi
    exact lt_irrefl _ hi
  have hd : sign (dir f p) = sign (slope f) * sign (pole f - p.2) * sign (det f p) := by
    rw [he,sign_mul (mul_ne_zero h.nz (sub_ne_zero.mpr hn)) (hg p hp),
      sign_mul h.nz (sub_ne_zero.mpr hn)]
  have hs : sign (slope f)^2 = 1 := by unfold sign; split <;> norm_num
  rw [after hu]
  rcases lt_or_gt_of_ne hn with hf|hf
  · have hh : sign (pole f-p.2) = -1 := by simp [sign,(sub_neg.mpr hf).not_gt]
    rw [before hf,hd,hh]
    linear_combination -sign (det f p) * hs
  · have hh : sign (pole f-p.2) = 1 := by simp [sign,sub_pos.mpr hf]
    rw [after hf,hd,hh]
    linear_combination -sign (det f p) * hs

theorem signed_sum {f : Coeff} (h : Usable f) (hg : SimpleZeros f)
    {s : Finset Plane} (hs : ∀ p, p ∈ s ↔ vel f p = 0) :
    ∑ p ∈ s, sign (det f p) = leadingTag f := by
  have hlo : ∀ᶠ t : ℝ in atBot, (∀ p ∈ s, t < p.2) ∧ on (eliminant f t) = on (leadResultant f) :=
    ((eventually_all_finset s).mpr fun p _ => eventually_lt_atBot p.2).and
      (far tendsto_inv_atBot_zero ((eventually_lt_atBot 0).mono fun _ h => h.ne) h)
  have hhi : ∀ᶠ t : ℝ in atTop, (∀ p ∈ s, p.2 < t) ∧ on (eliminant f t) = on (leadResultant f) :=
    ((eventually_all_finset s).mpr fun p _ => eventually_gt_atTop p.2).and
      (far tendsto_inv_atTop_zero ((eventually_gt_atTop 0).mono fun _ h => h.ne') h)
  obtain ⟨u,hu,hu'⟩ := hlo.exists
  obtain ⟨v,hv,hv'⟩ := hhi.exists
  have hz (y : ℝ) (hy : eliminant f y = 0) : ∃ p ∈ s, p.2 = y :=
    ⟨_,(hs _).mpr (recover h hy),rfl⟩
  have hi : Set.InjOn Prod.snd (s : Set Plane) :=
    fun _ hp _ hq he => inj h ((hs _).mp hp) ((hs _).mp hq) he
  have hd (p : Plane) (hp : p ∈ s) : dir f p ≠ 0 ∧ ∃ w : ℝ → ℝ,
      Continuous w ∧ dir f p = w p.2 ∧ ∀ t, eliminant f t = (t-p.2) * w t := by
    have he := (hs p).mp hp
    refine ⟨mul_ne_zero (neg_ne_zero.mpr (no_pole h (project he))) (hg p he),
      divided f p.2, divided_continuous _ _, (derivative_det he).symm,?_⟩
    intro t
    simpa only [project he,sub_zero] using difference f p.2 t
  have hcross := crossings (eliminant_continuous f) hz hi hd
  have hu0 : jumps s Prod.snd (dir f) u = 0 :=
    Finset.sum_eq_zero fun p hp => before (hu _ hp)
  have hv0 : jumps s Prod.snd (dir f) v = 0 := by
    simpa only [hu0,hv',hu',sub_self,sub_zero] using hcross u v
  have hp0 : jumps s Prod.snd (dir f) (pole f) = 1-on (leadResultant f) := by
    have hh : on (eliminant f (pole f)) = 1 := by simp [on,at_pole h]
    simpa only [hu0,hu',hh,sub_zero] using hcross u (pole f)
  have he : ∑ p ∈ s, sign (det f p) =
      sign (slope f)*(2*jumps s Prod.snd (dir f) (pole f) - jumps s Prod.snd (dir f) v) := by
    simp only [jumps,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p hp => individual h hg ((hs _).mp hp) (hv _ hp)
  rw [he,hv0,hp0,sub_zero]
  change sign (slope f)*(2*(1-on (leadResultant f))) =
    if leadResultant f < 0 then
      (if Binary.orient (f 3) (f 4) (f 5) (f 9) (f 10) (f 11) < 0 then -2 else 2) else 0
  rcases lt_or_gt_of_ne h.res with hr|hr
  · rcases lt_or_gt_of_ne h.nz with hk|hk <;>
      simp [on,sign,slope_sign f hr,hr,hr.not_gt,hk,hk.not_gt]
  · simp [on,hr,hr.not_gt]

end
end Chambers.Projection

namespace Chambers.Zeros
noncomputable section

private theorem sign_sum {f : Coeff} (hl : LeadingRegular f) (hs : SimpleZeros f)
    (h : Projection.Usable f) :
    (zeros f).ncard ≤ 4 ∧ ((zeros f).ncard : ℤ) - 2*(saddles f).ncard = leadingTag f := by
  classical
  let t := (finite hl hs).toFinset
  have ht : ∀ p, p ∈ t ↔ vel f p = 0 :=
    fun p => (finite hl hs).mem_toFinset
  have hz : (zeros f).ncard = t.card := ncard_eq_toFinset_card _ (finite hl hs)
  have hs' : (saddles f).ncard = (t.filter fun p => det f p < 0).card := by
    rw [show saddles f = (↑(t.filter fun p => det f p < 0) : Set Plane) by
      ext p
      simp [saddles,t]]
    exact ncard_coe_finset _
  rw [hz,hs']
  refine ⟨Projection.card_bound h (fun p hp => (ht p).mp hp),?_⟩
  rw [← Projection.signed_sum h hs ht]
  have heq : ∑ p ∈ t, Crossing.sign (det f p) =
      ∑ p ∈ t, (1 - (if det f p < 0 then (2 : ℤ) else 0)) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rcases lt_or_gt_of_ne (hs p ((ht p).mp hp)) with hh|hh <;>
      simp [Crossing.sign,hh,hh.not_gt]
  rw [heq,Finset.sum_sub_distrib,← Finset.sum_filter]
  simp [mul_comm]

theorem simple_persists {f : Coeff} (hl : LeadingRegular f) (hs : SimpleZeros f) :
    ∀ᶠ g in 𝓝 f, SimpleZeros g := by
  obtain ⟨b,hb,hbij⟩ := exists_bijections hl hs
  have ht : ∀ᶠ g in 𝓝 f, ∀ p ∈ zeros f, det g (b p g) ≠ 0 := by
    apply (finite hl hs).eventually_all.mpr
    intro p hp
    have hb' := (hb p hp).continuous.tendsto
    rw [(hb p hp).start] at hb'
    exact (tendsto_id.prodMk_nhds hb').eventually
      (det_continuous.continuousAt.eventually_ne (hs p hp))
  filter_upwards [hbij,ht] with g hg h'
  intro q hq
  obtain ⟨p,hp,rfl⟩ := hg.2.2 hq
  exact h' p hp

theorem leading_persists {f : Coeff} (hl : LeadingRegular f) :
    ∀ᶠ g in 𝓝 f, LeadingRegular g ∧ leadingTag g = leadingTag f := by
  let V := {f : Coeff | LeadingRegular f}
  have hc (i : Fin 12) : Continuous (fun g : ↥V => g.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have he : IsLocallyConstant (fun g : ↥V => leadingTag g) :=
    Binary.leadingClass_locallyConstant (hc 3) (hc 4) (hc 5) (hc 9) (hc 10) (hc 11)
      (fun g => (leading_criterion _).mp g.property)
  obtain ⟨u,hu,hx,he⟩ := he.exists_open ⟨f,hl⟩
  have ht : Subtype.val '' u ∈ 𝓝 f :=
    (open_leading_poly.isOpenMap_subtype_val _ hu).mem_nhds ⟨_,hx,rfl⟩
  filter_upwards [ht] with g hg
  obtain ⟨q,hq,rfl⟩ := hg
  exact ⟨q.property,he _ hq⟩

/-- The leading coefficient tag is the sum of the indices of the
finite zeros. Purely imaginary eigenvalues are allowed here. -/
theorem index_sum {f : Coeff} (hl : LeadingRegular f) (hs : SimpleZeros f) :
    (zeros f).ncard ≤ 4 ∧ ((zeros f).ncard : ℤ) - 2*(saddles f).ncard = leadingTag f := by
  obtain ⟨g,⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩ :=
    Projection.usable_near ((((leading_persists hl).and (simple_persists hl hs)).and
      (ncard_persists hl hs)).and (saddles_persist hl hs))
  have h := sign_sum h1 h3 h6
  rwa [h2,h4,h5] at h

theorem split_count {f : Coeff} (hf : f ∈ U) :
    (zeros f).ncard = (sources f).ncard + (sinks f).ncard + (saddles f).ncard := by
  have h := finite (regular_of_mem hf) (simple_of_mem hf)
  have ht : (sources f).Finite := h.subset fun _ hp => hp.1
  have hu : (sinks f).Finite := h.subset fun _ hp => hp.1
  have hv : (saddles f).Finite := h.subset fun _ hp => hp.1
  have he : zeros f = (sources f ∪ sinks f) ∪ saddles f := by
    ext p
    constructor
    · intro hp
      rcases lt_or_gt_of_ne (simple_of_mem hf p hp) with hh|hh
      · exact .inr ⟨hp,hh⟩
      rcases lt_or_gt_of_ne (trace_ne_zero hf p hp hh) with hk|hk
      · exact .inl (.inr ⟨hp,hh,hk⟩)
      · exact .inl (.inl ⟨hp,hh,hk⟩)
    · rintro ((hh|hh)|hh) <;> exact hh.1
  have hd : Disjoint (sources f) (sinks f) :=
    disjoint_left.mpr fun _ hp hq => hp.2.2.not_gt hq.2.2
  have hD : Disjoint (sources f ∪ sinks f) (saddles f) := by
    apply disjoint_left.mpr
    rintro _ (hp|hp) hq <;> exact hp.2.1.not_gt hq.2
  rw [he,ncard_union_eq hD (ht.union hu) hv,ncard_union_eq hd ht hu]

theorem profile_index {f : Coeff} (hf : f ∈ U) :
    (sources f).ncard + (sinks f).ncard + (saddles f).ncard ≤ 4 ∧
    ((sources f).ncard : ℤ) + (sinks f).ncard - (saddles f).ncard = leadingTag f := by
  have h := index_sum (regular_of_mem hf) (simple_of_mem hf)
  rw [split_count hf] at h
  omega

end
end Chambers.Zeros
