/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- An affine rectangle for every physical return with the indicated multiplier. -/
import AscendHeightBounds261
import AscendFlightCore261

import FourCycles.RegularNests
open Set FourCycles FourCycles.Saddle
open ChamberForceEnvelope (Gap Sector start bound)
open ChamberHeightBounds (small large)
noncomputable section
open Set FourCycles FourCycles.Saddle
namespace ChamberFlightLocation
private theorem branch_bounds {p : Params} {L : Loop p.field} (d : TwoArcs p L) {z : Plane} (hz : z ∈ Set.range L.z) :
    z.2 ∈ Icc d.lo d.hi := by
  rw [←d.periodic.image_Icc (sub_pos.mpr (d.ab.trans d.bc)) d.a,show d.a+(d.c-d.a)=d.c by ring] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  rcases le_total t d.b with hu|hu
  · exact ⟨d.rising_mono.monotoneOn ⟨le_rfl,d.ab.le⟩ ⟨ht.1,hu⟩ ht.1,
      d.rising_mono.monotoneOn ⟨ht.1,hu⟩ ⟨d.ab.le,le_rfl⟩ hu⟩
  rw [←d.cy]
  exact ⟨d.falling_anti.antitoneOn ⟨hu,ht.2⟩ ⟨d.bc.le,le_rfl⟩ ht.2,
    d.falling_anti.antitoneOn ⟨le_rfl,d.bc.le⟩ ⟨hu,ht.2⟩ hu⟩
end ChamberFlightLocation

namespace ChamberFlightLocation
variable {p : Params} {m : Plane} {L : Loop p.field} {a b c d r v M : ℝ}
def span (p : Params) (b : ℝ) := 1+(|1-p.A|+b+|p.C| *b^2+|p.e| *b+|p.j|)/p.q
def box (p : Params) (M : ℝ) := {z : Plane | z.2∈Icc (small p M) (large p M) ∧ |z.1| ≤ span p (large p M)}

theorem span_unit (h : Sector p) (hb : 0 ≤ b) : 1 ≤ span p b := by
  unfold span; have := h.q
  exact le_add_of_nonneg_right (by positivity)

theorem cauchy (h : Sector p) {z : Plane} (hy : 0 ≤ z.2) (hb : z.2 ≤ b)
    (he : (p.field.eval z).1=0) : |z.1| ≤ span p b := by
  have hq := h.q
  have hv := hy.trans hb
  by_cases hx : |z.1| ≤ 1
  · exact hx.trans (span_unit h hv)
  have ht : 1 < |z.1| := lt_of_not_ge hx
  have hs : 0 < |z.1| := zero_lt_one.trans ht
  rw [p.field_eval] at he
  have h₀ : |(1-p.A+z.2)*z.1| ≤ (|1-p.A|+b)*|z.1| := by
    rw [abs_mul]
    gcongr
    linarith only [abs_add_le (1-p.A) z.2,abs_of_nonneg hy,hb]
  have h₁ : |p.C*z.2^2| ≤ |p.C| *b^2 := by rw [abs_mul,abs_of_nonneg (sq_nonneg z.2)];gcongr
  have h₂ : |p.e*z.2| ≤ |p.e| *b := by rw [abs_mul,abs_of_nonneg hy];gcongr
  have hu : p.q*|z.1| ≤ |1-p.A|+b+|p.C| *b^2+|p.e| *b+|p.j| := by
    apply le_of_mul_le_mul_right _ hs
    have hr := le_mul_of_one_le_right (show 0 ≤ |p.C| *b^2+|p.e| *b+|p.j| by positivity) ht.le
    rw [mul_assoc,←pow_two,sq_abs]
    dsimp only [Prod.fst] at he
    linarith only [he,h₀,h₁,h₂,hr,neg_le_abs ((1-p.A+z.2)*z.1),
      neg_le_abs (p.C*z.2^2),neg_le_abs (p.e*z.2),neg_le_abs p.j]
  unfold span;field_simp;linarith only [hu,hq]

theorem abscissa (h : Sector p) (ht : ∀ z∈range L.z, 0 ≤ z.2 ∧ z.2 ≤ b) :
    ∀ z ∈ range L.z, |z.1| ≤ span p b := by
  obtain ⟨w,⟨t,rfl⟩,hw⟩ := L.compact.exists_isMaxOn (range_nonempty _) (f:=fun z => z.1^2)
    ((continuous_fst.pow 2).continuousOn)
  have hm : IsLocalMax (fun s => (L.z s).1^2) t :=
    Filter.Eventually.of_forall fun s => hw (mem_range_self s)
  have hf : HasDerivAt (fun s => (L.z s).1) (p.field.eval (L.z t)).1 t := by
    simpa using! (L.ode t).hasFDerivAt.fst.hasDerivAt
  have he := hm.hasDerivAt_eq_zero (hf.fun_pow 2)
  obtain ⟨hl,hh⟩ := ht _ (mem_range_self t)
  have hz : |(L.z t).1| ≤ span p b := by
    by_cases hu : (L.z t).1=0
    · rw [hu,abs_zero]; exact zero_le_one.trans (span_unit h (hl.trans hh))
    apply cauchy h hl hh
    simpa [mul_eq_zero,hu] using he
  intro z hv
  refine le_trans ?_ hz
  rw [←sq_le_sq₀ (abs_nonneg _) (abs_nonneg _),sq_abs,sq_abs]
  exact hw hv

theorem from_height (h : Sector p) (w : TwoArcs p L)
    (hz : max (w.paired h.range).i.h (w.paired h.range).e.h ≤ M) :
    range L.z ⊆ box p M := by
  have hM := ((w.paired h.range).i.h_pos.trans_le ((le_max_left _ _).trans hz)).le
  have h₀ := (ChamberHeightBounds.both h hM w.lo (w.pos w.a) ((le_max_left _ _).trans hz)).1
  have h₁ := (ChamberHeightBounds.both h hM w.hi (w.pos w.b) ((le_max_right _ _).trans hz)).2
  have hv (z : Plane) (ht : z ∈ range L.z) : z.2 ∈ Icc (small p M) (large p M) := by
    have hs := branch_bounds w ht
    exact ⟨h₀.trans hs.1,hs.2.trans h₁⟩
  intro z ht
  refine ⟨hv z ht,abscissa h (fun t he => ?_) z ht⟩
  exact ⟨(ChamberHeightBounds.lower_pos h hM).le.trans (hv t he).1,(hv t he).2⟩
open ChamberFlightTail (initial cost)
open FourCycles.Excursion (Flight)

def wing (p : Params) (m : Plane) (r v M : ℝ) :=
   ChamberFlightCore.cap p m (small p M) (large p M) r v M
def stop (p : Params) (m : Plane) (r v M c d : ℝ) :=
   ChamberFlightBound.cap M (bound p M) (wing p m r v M) c d
def limit (p : Params) (m : Plane) (r v M c d : ℝ) :=
   wing p m r v M+max 0 (Real.log (stop p m r v M c d/M))/d+cost d

theorem both (h : Sector p) (s : Gap a b c d) {F G : ℝ →ℝ} {f : Flight F} {g : Flight G}
    (hf : ChamberForceEnvelope.Covers p f a) (hg : ChamberForceEnvelope.Covers p g b)
    (hu : f.p.speed 0=g.p.speed 0) (he : f.duration ≤ g.duration)
    (hl : initial g (start p a b c d) ≤ wing p m r v (start p a b c d)) :
    let M := start p a b c d
    max f.h g.h ≤ stop p m r v M c d ∧ max f.duration g.duration ≤ limit p m r v M c d := by
  let M := start p a b c d
  have hm := zero_lt_one.trans (ChamberForceEnvelope.begin_pos h s)
  have hd := s.outer.1
  have hh := ChamberForceEnvelope.both h s hf hg
  have hz : max f.h g.h ≤ stop p m r v M c d := ChamberFlightBound.both hh hu he hl
  refine ⟨hz,?_⟩
  rw [max_eq_right he]
  change initial g M ≤ wing p m r v M at hl
  change g.duration ≤ limit p m r v M c d
  unfold limit
  by_cases ht : g.h ≤ M
  · unfold initial at hl
    rw [min_eq_right ht] at hl
    change g.duration ≤ wing p m r v M at hl
    linarith only [hl,ChamberFlightTail.cost_pos s.outer,
      show 0 ≤ max 0 (Real.log (stop p m r v M c d/M))/d by positivity]
  have ht' := lt_of_not_ge ht
  unfold initial at hl
  rw [min_eq_left ht'.le] at hl
  replace hm : 0 < M := hm
  have hv := Real.log_le_log (div_pos g.h_pos hm)
     (div_le_div_of_nonneg_right ((le_max_right _ _).trans hz) hm.le)
  linarith only [ChamberFlightTail.upper g hm s.outer ht' hh.above,hl,
      div_le_div_of_nonneg_right (hv.trans (le_max_right 0 _)) hd.le]


/-- The outer wing has larger slope. The cubic gap is required only there. -/
theorem outer (h : Sector p) (s : Gap p.γ (ChamberForceEnvelope.right p) c d)
    (he : p.field.eval m = 0) (hy : 0 < m.2) (hr : 0 < r) (hv : 0 < v)
    {Γ : Orbit} (hu : Γ ⊆ upperHalfPlane) {P : ℝ → ℝ} {x : ℝ}
    (hP : ReturnAt p.field Γ P x) (hm : 1 ≤ deriv P x)
    (heq : ∀ z ∈ Γ, r ≤ |z.1-m.1|+|z.2-m.2|) :
    let M := start p p.γ (ChamberForceEnvelope.right p) c d
    (∀ y ∈ Icc p.A (large p M), v*|y-m.2| ≤ |p.R y|) →
    Γ ⊆ box p (stop p m r v M c d) ∧
    ∃ L : Loop p.field, range L.z = Γ ∧ ∃ w : TwoArcs p L,
      max (w.paired h.range).i.duration (w.paired h.range).e.duration ≤ limit p m r v M c d := by
  intro M hR
  obtain ⟨L,hL,w,hw⟩ := flights_of_return h.range hu hP
  rw [hw,←Real.exp_zero,Real.exp_le_exp,sub_nonneg] at hm
  have ht : 0 < M := zero_lt_one.trans (ChamberForceEnvelope.begin_pos h s)
  have hL' := ChamberFlightCore.outer h.range w h.q h.top hy he
    (ChamberHeightBounds.lower_pos h ht.le) (ChamberHeightBounds.upper_pos h ht.le) hr hv ht
    (ChamberHeightBounds.both h ht.le) (fun t => heq _ (hL ▸ mem_range_self t)) hR
  let z := w.paired h.range
  obtain ⟨hx,hz⟩ := both h s (ChamberForceEnvelope.envA h z) (ChamberForceEnvelope.envB h z)
    z.common.1.symm hm hL'
  exact ⟨hL ▸ from_height h w hx,L,hL,w,hz⟩


/-- The inner wing has larger slope. The cubic gap is required only there. -/
theorem inner (h : Sector p) (s : Gap (ChamberForceEnvelope.right p) p.γ c d)
    (he : p.field.eval m = 0) (hy : 0 < m.2) (hr : 0 < r) (hv : 0 < v)
    {Γ : Orbit} (hu : Γ ⊆ upperHalfPlane) {P : ℝ → ℝ} {x : ℝ}
    (hP : ReturnAt p.field Γ P x) (hm : deriv P x ≤ 1)
    (heq : ∀ z ∈ Γ, r ≤ |z.1-m.1|+|z.2-m.2|) :
    let M := start p (ChamberForceEnvelope.right p) p.γ c d
    (∀ y ∈ Icc (small p M) p.A, v*|y-m.2| ≤ |p.R y|) →
    Γ ⊆ box p (stop p m r v M c d) ∧
    ∃ L : Loop p.field, range L.z = Γ ∧ ∃ w : TwoArcs p L,
      max (w.paired h.range).i.duration (w.paired h.range).e.duration ≤ limit p m r v M c d := by
  intro M hR
  obtain ⟨L,hL,w,hw⟩ := flights_of_return h.range hu hP
  rw [hw,←Real.exp_zero,Real.exp_le_exp,sub_nonpos] at hm
  have ht : 0 < M := zero_lt_one.trans (ChamberForceEnvelope.begin_pos h s)
  have hL' := ChamberFlightCore.inner h.range w h.q h.top hy he
    (ChamberHeightBounds.lower_pos h ht.le) (ChamberHeightBounds.upper_pos h ht.le) hr hv ht
    (ChamberHeightBounds.both h ht.le) (fun t => heq _ (hL ▸ mem_range_self t)) hR
  let z := w.paired h.range
  obtain ⟨hx,hz⟩ := both h s (ChamberForceEnvelope.envB h z) (ChamberForceEnvelope.envA h z)
    z.common.1 hm hL'
  rw [max_comm] at hx hz
  exact ⟨hL ▸ from_height h w hx,L,hL,w,hz⟩

end ChamberFlightLocation
