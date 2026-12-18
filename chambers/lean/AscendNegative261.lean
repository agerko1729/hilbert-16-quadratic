/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import FourCycles.SignedReduction
import FourCycles.SourceSink
import FourCycles.LargerCount
import FourCycles.SourceWeakTerminal
import FourCycles.WeakMatch
import FourCycles.DoubleCount

/-!
Regular-orbit inputs for the negative leading degree. This file uses
agerko1729/hilbert-16-quadratic at 6d37592575d94f88fe62dfdfc4c5bff25506a7fd.
All return signs below concern the forward physical first hit. The
weak-contact theorem applies at every low index. Neither it nor the
single-orbit sink test assumes any additional periodic orbit.
-/

open FourCycles Set FourCycles.Saddle

noncomputable section
namespace ChamberNegative

theorem negative_three (F : Field) (h : F.negativeDefinite) (m : Plane) :
    (F.nest m).encard ≤ 3 := by
  have hf : ¬ 4 ≤ (F.nest m).encard := by
    intro ha
    obtain ⟨G,_,hg,h₄⟩ := Retention.strongFour_fixed ha
    have hn : G.negativeDefinite := by
      intro z hz
      change G.quad.det z < 0
      rw [hg]
      exact h z hz
    exact strongFour_negative G hn h₄
  apply (ENat.lt_add_one_iff (by simp : (3:ℕ∞) ≠ ⊤)).mp
  simpa only [show (3:ℕ∞)+1=4 from rfl] using lt_of_not_ge hf

private theorem region {p : Params} (hA : 0 < p.A)
    (hl : -(1/2) < p.q) (hq : p.q < 0) (ht : 0 < p.θ) : LowIndex p := by
  apply Params.low_negative _ hl hq ht
  refine ⟨hA,?_,hq.ne,?_⟩
  · unfold Params.k
    linarith only [hq]
  · linarith only [hl]

theorem source_two {p : Params} (hA : 0 < p.A)
    (hl : -(1/2) < p.q) (hq : p.q < 0) (ht : 0 < p.θ)
    {m : Plane} (he : p.field.eval m = 0) (hm : p.A < m.2) :
    (p.field.nest m).encard ≤ 2 := by
  obtain hv | ⟨q,hindex,H,hα,hfour⟩ := (region hA hl hq ht).sink_or_two he hm
  · exact hv
  have hneg : NegativeSink q := ⟨H.reg,H.index,hindex.trans_lt hq,hα.1,H.θ.le⟩
  exact (negative_sink_of_large large_sink_test hneg hfour).elim

private theorem ray_flights {p : Params} (hp : p.saddleRange) {m : Plane} {r : ℝ}
    (he : p.field.eval m = 0) (ha : 0 < m.2) (hr : 0 < r)
    (hh : p.field.FirstHit (markRay m) (launch m r) (launch m r)) :
    ∃ s : Flights p, deriv (rayReturn p.field m) r =
      Real.exp (s.e.duration - s.i.duration) := by
  obtain ⟨L,_,hs,hno,hd⟩ := Perko.Chart.hit_loop (c := chart p) he ha hr hh
  obtain ⟨d⟩ := nonempty_twoArcs_of_range hp.1 hp.2.2.2 L ha hs
  refine ⟨d.paired hp,?_⟩
  rw [d.paired_duration hp,d.integral_eq hno]
  exact hd

theorem sink_single {p : Params} (hA : 0 < p.A) (hq : p.q < 0)
    (hn : p.q ≠ -1) (hc : 1+2*p.q ≠ 0) (hα : 0 < p.α) (hθ : 0 ≤ p.θ)
    {m : Plane} {r : ℝ} (he : p.field.eval m = 0) (ha : 0 < m.2) (hr : 0 < r)
    (hh : p.field.FirstHit (markRay m) (launch m r) (launch m r))
    (hmul : deriv (rayReturn p.field m) r ≤ 1) :
    -(1/2) < p.q ∧ 0 < p.θ ∧ 0 < p.β ∧ p.pStar < p.p ∧
      (p.β+p.α)*p.f p.p < p.θ ∧
      ∃ l n, 0 < l ∧ l < p.A ∧ p.A < n ∧ height p l = height p n ∧
        W p n = W p l ∧ slope p l ≤ slope p n ∧ p.f p.p ≤ D p l n := by
  have hk : 0 < p.k := by unfold Params.k; linarith only [hq]
  have hp : p.saddleRange := ⟨hA,hk.ne',hq.ne,hc⟩
  have h : NegativeSink p := ⟨hp,hn,hq,hα,hθ⟩
  obtain ⟨s,hd⟩ := ray_flights hp he ha hr hh
  rw [hd,←Real.exp_zero,Real.exp_le_exp] at hmul
  have hs := sub_nonpos.mp hmul
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.bounds hs
  have hqlo : -(1/2) < p.q := by
    have hu : p.p < 1 := (z_mem hA).2
    unfold Params.pStar Params.k at h₃
    linarith only [h₃,hu]
  obtain ⟨l,n,hl,hlA,hAn,heq,hm,h₅⟩ := h.witness hs
  exact ⟨hqlo,h₁,h₂,h₃,h₄,l,n,hl,hlA,hAn,heq,hm,h₅,
    (h.necessary hl hlA hAn heq hm h₅).2.2.2⟩

private theorem beta_weight {p : Params} (hA : 0 < p.A) (hq : p.q < 0)
    (hp : p.pStar < p.p) {l n : ℝ} (hl : 0 < l) (hlA : l < p.A) (hAn : p.A < n) :
    (1+p.A)*(CommonSource.U p n*CommonSource.r p n-CommonSource.U p l*CommonSource.r p l)
    < (CommonSource.U p n-CommonSource.U p l) * (4*(1+p.k-p.p)^3/27) := by
  let c := 1+p.k-p.p
  let d := 4*c^3/27
  have hk : 1 < p.k := by unfold Params.k; linarith only [hq]
  have hpc : 2*c < 3*p.p := by unfold c Params.pStar at *; linarith only [hp]
  have hp₁ : p.p < 1 := (z_mem hA).2
  have hc : 0 < c := by unfold c; linarith only [hk,hp₁]
  have hA₁ : 1 < p.A := by
    have hh : 1/2 < p.p := by unfold Params.pStar at hp; linarith only [hk,hp]
    change 1/2 < p.A/(1+p.A) at hh
    rw [lt_div_iff₀ (by linarith)] at hh
    linarith only [hh]
  have hn := hA.trans hAn
  have hn₁ : 1 < CommonSource.U p n := by
    unfold CommonSource.U
    rw [lt_div_iff₀ (by positivity)]
    linarith only [hA,mul_pos (sub_pos.mpr hA₁) hn]
  have hl₀ : CommonSource.U p l < 0 :=
    div_neg_of_pos_of_neg (sq_pos_of_pos hl) (mul_neg_of_neg_of_pos (sub_neg.mpr hlA) (by linarith))
  have hs : 1 < CommonSource.U p n-CommonSource.U p l := by linarith only [hn₁,hl₀]
  have hmax (v : ℝ) (hv : 0 ≤ v) : v^2*(c-v) ≤ d := by
    unfold d
    linarith only [mul_nonneg (sq_nonneg (v-2*c/3)) (show 0 ≤ v+c/3 by linarith)]
  have hu : p.p < z n := z_order hA hAn
  have h₁ : z n < 1 := (z_mem hn).2
  have h₀ : 0 < z n := (z_mem hn).1
  have hu' : c-1 < (z n)^2*(c-z n) := by
    have hh : (c-1)*(1+z n) < (z n)^2 := by
      have ha : c-1 < (3*z n-2)/2 := by linarith only [hu,hpc]
      linarith only [mul_lt_mul_of_pos_right ha (show 0 < 1+z n by linarith),
        mul_pos (sub_pos.mpr h₁) (show 0 < 2+z n by linarith)]
    linarith only [mul_pos (sub_pos.mpr h₁) (sub_pos.mpr hh)]
  have hd : c-1 < d := hu'.trans_le (hmax _ h₀.le)
  have heq (y : ℝ) (hy : 0 < y) (hyA : y ≠ p.A) :
      (1+p.A)*(CommonSource.U p y*CommonSource.r p y)
        = CommonSource.U p y*(c-1)-(z y)^2*(c-z y) := by
    unfold CommonSource.U CommonSource.r c z Params.k Params.p
    field_simp
    ring
  change _ < _ * d
  linarith only [heq n hn hAn.ne',heq l hl hlA.ne,hu',hmax _ (z_mem hl).1.le,
    mul_pos (sub_pos.mpr hs) (sub_pos.mpr hd)]

/-- The two stronger coefficient inequalities used in the duration
comparison follow from the same single nonrepelling orbit. -/
theorem sink_quantitative {p : Params} (hA : 0 < p.A) (hq : p.q < 0)
    (hn : p.q ≠ -1) (hc : 1+2*p.q ≠ 0) (hα : 0 < p.α) (hθ : 0 ≤ p.θ)
    {m : Plane} {r : ℝ} (he : p.field.eval m = 0) (ha : 0 < m.2) (hr : 0 < r)
    (hh : p.field.FirstHit (markRay m) (launch m r) (launch m r))
    (hmul : deriv (rayReturn p.field m) r ≤ 1) :
    (1+p.A)*p.θ < p.β*(4*(1+p.k-p.p)^3/27) ∧
      (p.k-p.p)*p.α < p.A*(p.θ-p.β*p.f p.p) := by
  obtain ⟨_,_,hb,hpp,_,l,n,hl,hlA,hAn,heq,hm,hs,hf⟩ :=
    sink_single hA hq hn hc hα hθ he ha hr hh hmul
  have hk : 0 < p.k := by unfold Params.k; linarith only [hq]
  have hak : 0 < p.k-p.p := by
    have hh' : p.p < 1 := (z_mem hA).2
    unfold Params.k
    linarith only [hq,hh']
  have hp : p.saddleRange := ⟨hA,hk.ne',hq.ne,hc⟩
  have h : NegativeSink p := ⟨hp,hn,hq,hα,hθ⟩
  have hew := h.secants hl hlA hAn heq hm
  obtain ⟨hd,_,ht⟩ := secant_bounds hp hk hl hlA hAn
  have hn₀ := hA.trans hAn
  have hnA := sub_pos.mpr hAn
  have hβD := mul_pos hb (h.Dpos hl hlA hAn)
  have hT : 0 < T p l n := (one_div_pos.mpr hnA).trans ht
  constructor
  · have hg (y : ℝ) (hy : y = l ∨ y = n) :
        CommonSource.G p y < p.β*CommonSource.r p y-p.θ := by
      have hby : CommonSource.b p y < -p.q*T p l n := by
        rcases hy with rfl | rfl
        · apply lt_trans _ (mul_pos (neg_pos.mpr hq) hT)
          unfold CommonSource.b Params.k
          exact div_neg_of_neg_of_pos (by linarith only [hA,mul_pos_of_neg_of_neg hq (sub_neg.mpr hlA)])
            (sq_pos_of_neg (sub_neg.mpr hlA))
        apply lt_trans _ (mul_lt_mul_of_pos_left ht (neg_pos.mpr hq))
        unfold CommonSource.b Params.k
        rw [mul_one_div,div_lt_div_iff₀ (sq_pos_of_pos hnA) hnA]
        linarith only [mul_pos hA hnA]
      have h₁ : p.α*T p l n < p.θ := by linarith only [hew,hβD]
      unfold CommonSource.G Params.k
      linarith only [mul_lt_mul_of_pos_left hby hα,mul_lt_mul_of_pos_left h₁ (neg_pos.mpr hq)]
    have hul : CommonSource.U p l < 0 :=
      div_neg_of_pos_of_neg (sq_pos_of_pos hl) (mul_neg_of_neg_of_pos (sub_neg.mpr hlA) (by linarith))
    have hun : 0 < CommonSource.U p n :=
      div_pos (sq_pos_of_pos hn₀) (mul_pos hnA (by linarith))
    rw [CommonSource.slope_eq p hl hlA.ne,CommonSource.slope_eq p hn₀ hAn.ne'] at hs
    have ha₁ : p.θ*(CommonSource.U p n-CommonSource.U p l) <
        p.β*(CommonSource.U p n*CommonSource.r p n-CommonSource.U p l*CommonSource.r p l) := by
      linarith only [hs,mul_lt_mul_of_pos_left (hg n (.inr rfl)) hun,
        mul_lt_mul_of_neg_left (hg l (.inl rfl)) hul]
    apply (mul_lt_mul_iff_left₀ (sub_pos.mpr (hul.trans hun))).mp
    linarith only [mul_lt_mul_of_pos_left ha₁ (show 0 < 1+p.A by linarith),
      mul_lt_mul_of_pos_left (beta_weight hA hq hpp hl hlA hAn) hb]
  have he' : p.f p.p = 1/(1+p.A+p.A/(p.k-p.p)) := by
    have h₁ : (1+p.A)*(1-p.p) = 1 := by unfold Params.p; field_simp; ring
    have h₂ : p.A*(1-p.p) = p.p := by unfold Params.p; field_simp; ring
    rw [Params.f,div_eq_div_iff hk.ne' (by positivity)]
    field_simp
    linarith only [congrArg (·*(p.k-p.p)) h₁,h₂]
  have h₁ := hf.trans_lt hd
  rw [he',div_lt_div_iff₀ (by positivity) (by positivity)] at h₁
  have h₂ : n-p.A < p.A/(p.k-p.p) := by linarith only [h₁]
  have h₃ : p.k-p.p < p.A*T p l n := by
    have hl' := (lt_div_iff₀ hak).mp h₂
    have hm' : p.k-p.p < p.A/(n-p.A) := (lt_div_iff₀ hnA).mpr (by linarith only [hl'])
    simpa only [mul_one_div] using hm'.trans (by simpa only [mul_one_div] using mul_lt_mul_of_pos_left ht hA)
  linarith only [mul_lt_mul_of_pos_right h₃ hα,
    mul_le_mul_of_nonneg_left hf (mul_pos hA hb).le,congrArg (p.A*·) hew]

theorem weak_location {p : Params} (hi : LowIndex p) (hα : p.α = 0)
    {m : Plane} {r : ℝ} (he : p.field.eval m = 0) (ha : 0 < m.2) (hr : 0 < r)
    (hh : p.field.FirstHit (markRay m) (launch m r) (launch m r))
    (hmul : deriv (rayReturn p.field m) r ≤ 1) :
    p.θ < p.β ∧ p.pStar < p.p ∧ p.f p.p < p.θ/p.β ∧
      ∃ w : Shape p, CubicWeak w := by
  obtain ⟨s,hd⟩ := ray_flights hi.reg he ha hr hh
  rw [hd,←Real.exp_zero,Real.exp_le_exp] at hmul
  have hs := sub_nonpos.mp hmul
  obtain ⟨b⟩ := hi.source hα.le s.matched
  have hstar : p.pStar < p.p := by
    by_contra! h
    exact hs.not_gt (hi.weak_repels hα (.inl h) s)
  have hv : p.f p.p < p.θ/p.β := by
    by_contra! h
    rcases h.eq_or_lt with heq | hlt
    · exact hs.not_gt (weak_equal_repels hi.reg hi.index hi.hk hα b.hβ hi.θ heq s)
    · exact hs.not_gt (hi.weak_repels hα (.inr hlt) s)
  exact ⟨b.β,hstar,hv,b.w,b.weak_shape s.matched (b.peak_below hv)⟩

theorem neutral_weak {p : Params} (hi : LowIndex p) (hα : p.α = 0)
    {m : Plane} {r : ℝ} (he : p.field.eval m = 0) (ha : 0 < m.2) (hr : 0 < r)
    (hh : p.field.FirstHit (markRay m) (launch m r) (launch m r))
    (hn : deriv (rayReturn p.field m) r = 1) :
    0 < iteratedDeriv 2 (rayReturn p.field m) r := by
  obtain ⟨hβ,_,_,w,hw⟩ := weak_location hi hα he ha hr hh hn.le
  obtain ⟨d⟩ := Saddle.ray_data p hi.reg he ha hr hh
  have hprof : Saddle.WeakPower.Profile p := ⟨hi.reg,⟨hi.lo,hi.hi⟩,hi.θ.trans hβ⟩
  have hl : 0 < (Saddle.Measure.lower p).y d.i.v.h := by
    have heq : d.i.v.h = p.A-d.v.rows.l := d.i.height
    rw [heq]
    change 0 < p.A+(-1)*(p.A-d.v.rows.l)
    linarith only [d.v.rows.low]
  apply d.curvature_pos hn
  exact Saddle.Measure.strict_profile hprof hw hα d.o d.i hl (d.duration hn)
    (d.s.i.landing.trans d.s.o.landing.symm)

theorem neutral_nonsink {p : Params} (hA : 0 < p.A)
    (hl : -(1/2) < p.q) (hq : p.q < 0) (ht : 0 < p.θ) (hα : p.α ≤ 0)
    {m : Plane} {r : ℝ} (he : p.field.eval m = 0) (ha : 0 < m.2) (hr : 0 < r)
    (hh : p.field.FirstHit (markRay m) (launch m r) (launch m r))
    (hn : deriv (rayReturn p.field m) r = 1) :
    0 < iteratedDeriv 2 (rayReturn p.field m) r := by
  have hi := region hA hl hq ht
  rcases hα.lt_or_eq with h | h
  · exact hi.neutral h he ha hr hh hn
  · exact neutral_weak hi h he ha hr hh hn

/-- A single neutral orbit, or two orbits on opposite sides of
multiplier one, must belong to one of the three displayed rows. -/
theorem active_rows {p : DoubleParams} (z : p.SmallRegion) {m : Plane}
    (he : p.field.eval m = 0) (ha : 0 < m.2) {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (h₁ : p.field.FirstHit (markRay m) (launch m r) (launch m r))
    (h₂ : p.field.FirstHit (markRay m) (launch m t) (launch m t))
    (lo : deriv (rayReturn p.field m) r ≤ 1) (hi : 1 ≤ deriv (rayReturn p.field m) t) :
    (p.K < m.2 ∧ 0 < p.U ∧ p.V < 0 ∧ p.PH.d < 0 ∧ -p.V < p.U) ∨
    (m.2 ∈ Ioo 1 p.K ∧ ((0 < p.U ∧ p.V < 0 ∧ 0 < p.PL.d) ∨
      (p.U < 0 ∧ 0 < p.V ∧ 0 < p.PH.d))) := by
  have hn : ¬ (m.2 = 1 ∨ m.2 = p.K) := by
    intro hm
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr lo) (sub_nonneg.mpr hi)).not_gt
      (z.terminal he ha hm hr ht h₁ h₂)
  obtain ⟨_,g,hc,hg⟩ := DoubleParams.graph_of_hit z.hp he ha hr h₁
  obtain ⟨_,f,_,hf⟩ := DoubleParams.graph_of_hit z.hp he ha ht h₂
  rw [hg,←Real.exp_zero,Real.exp_le_exp] at lo
  rw [hf,←Real.exp_zero,Real.exp_le_exp] at hi
  have hl : 1 < m.2 := by
    by_contra! h
    rcases h.lt_or_eq with h | h
    · exact lo.not_gt (g.small_below z.hp z.hQ z.hL h)
    · exact hn (.inl h)
  rcases lt_or_gt_of_ne (show m.2 ≠ p.K from fun h => hn (.inr h)) with h | h
  · have hm : m.2 ∈ Ioo 1 p.K := ⟨hl,h⟩
    rcases lt_or_ge p.U 0 with hu | hu
    · obtain ⟨hv,hd⟩ := g.small_upper_required z.hp z.hq z.hQ hm hu
      exact .inr ⟨hm,.inr ⟨hu,hv,hd⟩⟩
    rcases lt_or_ge p.V 0 with hv | hv
    · obtain ⟨hu,hd⟩ := g.small_lower_required z.hp z.hQ hm hv
      exact .inr ⟨hm,.inl ⟨hu,hv,hd⟩⟩
    exact (hi.not_gt (f.small_positive_attracts z.hp z.hq z.hQ z.hL h.le hu hv)).elim
  have hu : 0 < p.U := by
    by_contra! hu
    obtain ⟨c,h'⟩ := g.high_active z.hp.1 h
    have hv := g.V_neg z.hp.1 (h'.bot.trans_lt h'.start).le h
    exact lo.not_gt (g.small_high_repels z.hp z.hq z.hQ z.hL hl hu hv.le)
  exact .inl ⟨h,hu,g.small_sink_required hc z h hu⟩

theorem both_neutral {p : DoubleParams} (z : p.SmallRegion) {m : Plane} {r : ℝ}
    (he : p.field.eval m = 0) (ha : 0 < m.2) (hr : 0 < r)
    (hh : p.field.FirstHit (markRay m) (launch m r) (launch m r))
    (hn : deriv (rayReturn p.field m) r = 1) :
    (p.K < m.2 ∧ iteratedDeriv 2 (rayReturn p.field m) r < 0) ∨
    (m.2 ∈ Ioo 1 p.K ∧ 0 < iteratedDeriv 2 (rayReturn p.field m) r) := by
  have h := DoubleParams.small_signs p z he ha hr hh hn
  rcases active_rows z he ha hr hr hh hh hn.le hn.ge with hv | hv
  · exact .inl ⟨hv.1,h.2 hv.1⟩
  · exact .inr ⟨hv.1,h.1 hv.1⟩

end ChamberNegative
end
