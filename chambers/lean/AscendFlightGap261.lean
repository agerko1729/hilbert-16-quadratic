/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Explicit slope thresholds and a cubic lower modulus for the compact wing. -/
import AscendFlightLocation261
import AscendFlightPeriod261
open Set FourCycles
open ChamberForceEnvelope (Gap Sector right)
open ChamberFlightTail (Low par)
open ChamberHeightBounds (small large)
noncomputable section
namespace ChamberFlightGap
variable {p : Params} {m : Plane} {a b c d x y M : ℝ}
def base (p : Params) := p.q*p.t
def step (p : Params) := min |right p-p.γ| (min (base p) (1/2-base p))/3

theorem low (h : Sector p) : Low (base p) ∧ par (base p)=p.γ := by
  have hq := h.q
  unfold Low base par Params.γ Params.t
  refine ⟨⟨by positivity,by field_simp;linarith⟩,?_⟩
  field_simp;ring

theorem moves (h : Sector p) (hg : right p≠p.γ) :
    0 < step p ∧ 2*step p< |right p-p.γ| ∧
    2*step p<base p ∧ 2*step p<1/2-base p := by
  have hv := (low h).1
  have hu := abs_pos.mpr (sub_ne_zero.mpr hg)
  have hh := lt_min hu (lt_min hv.1 (sub_pos.mpr hv.2))
  have ha := min_le_left |right p-p.γ| (min (base p) (1/2-base p))
  have hb := min_le_right |right p-p.γ| (min (base p) (1/2-base p))
  unfold step
  refine ⟨by linarith only [hh],by linarith only [ha,hh],?_,?_⟩
  · linarith only [hh,hb.trans (min_le_left _ _)]
  linarith only [hh,hb.trans (min_le_right _ _)]

theorem slopes (h : Low x) (ht : Low y) (hu : x<y) :
    par x < par y ∧ par y-par x≤y-x := by
  have hz := sub_pos.mpr hu
  have h₀ : 0 < 1-y-x := by linarith only [h.2,ht.2]
  unfold par
  constructor
  · linarith only [mul_pos hz h₀]
  linarith only [mul_pos hz (add_pos h.1 ht.1)]

theorem large_right (h : Sector p) (hg : p.γ < right p) :
    Gap p.γ (right p) (base p+step p) (base p+2*step p) := by
  obtain ⟨hz,ht⟩ := low h
  obtain ⟨hv,hs,_,hu⟩ := moves h hg.ne'
  rw [abs_of_pos (sub_pos.mpr hg)] at hs
  have hc : Low (base p+step p) := ⟨by linarith only [hz.1,hv],by linarith only [hu,hv]⟩
  have hd : Low (base p+2*step p) := ⟨by linarith only [hz.1,hv],by linarith only [hu]⟩
  have hl := (slopes hz hc (by linarith only [hv])).1
  have hr := (slopes hz hd (by linarith only [hv])).2
  exact ⟨hc,hd,by linarith only [hv],by linarith only [ht,hl],by linarith only [hr,ht,hs]⟩

theorem large_left (h : Sector p) (hg : right p < p.γ) :
    Gap (right p) p.γ (base p-2*step p) (base p-step p) := by
  obtain ⟨hz,ht⟩ := low h
  obtain ⟨hv,hs,hu,_⟩ := moves h hg.ne
  rw [abs_of_neg (sub_neg.mpr hg)] at hs
  have hc : Low (base p-2*step p) := ⟨by linarith only [hu],by linarith only [hz.2,hv]⟩
  have hd : Low (base p-step p) := ⟨by linarith only [hu,hv],by linarith only [hz.2,hv]⟩
  have hl := (slopes hc hz (by linarith only [hv])).2
  have hr := (slopes hd hz (by linarith only [hv])).1
  exact ⟨hc,hd,by linarith only [hv],by linarith only [ht,hl,hs],by linarith only [hr,ht]⟩

/-- The Boolean parameter is true if the right wing has larger slope. -/
def lesser (r : Bool) (p : Params) := if r then p.γ else right p
def greater (r : Bool) (p : Params) := if r then right p else p.γ
def lower (r : Bool) (p : Params) (M : ℝ) := if r then p.A else small p M
def upper (r : Bool) (p : Params) (M : ℝ) := if r then large p M else p.A
def timeOrder (r : Bool) (s : ℝ) := if r then 1 ≤ s else s ≤ 1
def start (r : Bool) (p : Params) (c d : ℝ) := ChamberForceEnvelope.start p (lesser r p) (greater r p) c d
def width (p : Params) (m : Plane) (r v M c d : ℝ) :=
    ChamberFlightLocation.span p (large p (ChamberFlightLocation.stop p m r v M c d))
def period (p : Params) (m : Plane) (r v M c d δ : ℝ) :=
  let X := width p m r v M c d
  ChamberFlightPeriod.periodBound p X δ
     (r/ChamberFlightPeriod.speedDen p m X (p.A-δ) (p.A+δ) v) δ
     (ChamberFlightLocation.limit p m r v M c d)

theorem thresholds {s : Bool} (h : Sector p) (hg : lesser s p < greater s p) :
    ∃ c d, Gap (lesser s p) (greater s p) c d := by
  cases s
  · exact ⟨_,_,large_left h hg⟩
  exact ⟨_,_,large_right h hg⟩

theorem interval (s : Bool) (h : Sector p) (hm : 0 ≤ M) :
   0 < lower s p M ∧ lower s p M ≤ p.A ∧ p.A ≤ upper s p M := by
  have he := ChamberHeightBounds.both h hm p.A h.A (by rw [Saddle.height_zero];exact hm)
  cases s
  · exact ⟨ChamberHeightBounds.lower_pos h hm,he.1,le_rfl⟩
  exact ⟨h.A,le_rfl,he.2⟩

theorem stop_pos (hM : 0<M) (r v c d : ℝ) :
    0 < ChamberFlightLocation.stop p m r v M c d :=
  (mul_pos hM (Real.exp_pos _)).trans_le (le_max_left _ _)

open FourCycles.Saddle (TwoArcs)
open ChamberFlightLocation (box stop)

def Clear (s : Bool) (p : Params) (m : Plane) :=
   ∀ z : Plane, 0<z.2 → (if s then p.A≤z.2 else z.2≤p.A) → p.field.eval z=0 → z=m

theorem clear {s : Bool} (h : Sector p) (hm : 0 ≤ M) (hg : Clear s p m) :
    ∀ y∈Icc (lower s p M) (upper s p M), p.R y=0 → y=m.2 := by
  intro y hy he
  have hv := (interval s h hm).1.trans_le hy.1
  have ht : (if s then p.A≤y else y≤p.A) := by
    cases s
    · exact hy.2
    exact hy.1
  have hu := hg (p.xNull y,y) hv ht (by rw [p.field_nullcline hv.ne',he];rfl)
  exact congrArg Prod.snd hu

theorem bounds (s : Bool) (h : Sector p) (g : Gap (lesser s p) (greater s p) c d)
    {r v δ : ℝ} (he : p.field.eval m=0) (hy : 0 < m.2) (hr : 0 < r) (hv : 0 < v)
    (hδ : 0 < δ) (ha : δ < p.A)
    {Γ : Orbit} (hu : Γ ⊆ upperHalfPlane) {P : ℝ → ℝ} {x : ℝ}
    (hP : ReturnAt p.field Γ P x) (ht : timeOrder s (deriv P x))
    (heq : ∀ z∈Γ, r ≤ ChamberFlightRadius.euclid (z-m)) :
    let M := start s p c d
    (∀ y∈Icc (lower s p M-δ) (upper s p M+δ), v*|y-m.2|≤|p.R y|) →
    Γ ⊆ box p (stop p m r v M c d) ∧
    ∃ L : Loop p.field, range L.z = Γ ∧ ∃ w : TwoArcs p L,
      w.c-w.a ≤ period p m r v M c d δ := by
  intro M hR
  have hM : 0<M := zero_lt_one.trans (ChamberForceEnvelope.begin_pos h g)
  have hx := interval s h hM.le
  have hr' (z : Plane) (hz : z∈Γ) : r ≤ |z.1-m.1|+|z.2-m.2| :=
    (heq _ hz).trans (ChamberFlightRadius.euclid_le_sum _)
  have hv' (y : ℝ) (h₀ : y∈Icc (lower s p M) (upper s p M)) :=
     hR y ⟨(sub_le_self _ hδ.le).trans h₀.1,h₀.2.trans (le_add_of_nonneg_right hδ.le)⟩
  have hf : Γ ⊆ box p (stop p m r v M c d) ∧
      ∃ L : Loop p.field, range L.z = Γ ∧ ∃ w : TwoArcs p L,
      max (w.paired h.range).i.duration (w.paired h.range).e.duration ≤
        ChamberFlightLocation.limit p m r v M c d := by
    cases s
    · exact ChamberFlightLocation.inner h g he hy hr hv hu hP ht hr' hv'
    exact ChamberFlightLocation.outer h g he hy hr hv hu hP ht hr' hv'
  obtain ⟨hf,L,hL,w,hw⟩ := hf
  refine ⟨hf,L,hL,w,ChamberFlightPeriod.separated h.range w he ?_ hr hv hδ ha ?_ ?_ hw⟩
  · exact zero_le_one.trans (ChamberFlightLocation.span_unit h
          (ChamberHeightBounds.upper_pos h (stop_pos hM r v c d).le).le)
  · intro z hz _
    rw [hL] at hz
    exact ⟨(hf hz).2,hr' z hz⟩
  intro y hh
  apply hR _ ⟨by linarith only [hh.1,hx.2.1],by linarith only [hh.2,hx.2.2]⟩

end ChamberFlightGap
