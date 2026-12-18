/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Bounded periods and an affine compact set, locally uniformly in the coefficients. -/
import AscendFlightGap261
open Set Filter FourCycles ChamberFlightGap
open ChamberForceEnvelope (Sector Gap)
open ChamberHeightBounds (small large)
open ChamberFlightLocation (box stop)
open scoped Topology
noncomputable section
namespace ChamberFlightCompact
variable {X : Type*} [TopologicalSpace X] {p : X → Params} {m : X → Plane}
    {x : X} {s : Bool} {r v c d δ : ℝ}

structure Family (p : X → Params) (m : X → Plane) (x : X) : Prop where
  A : ContinuousAt (fun i => (p i).A) x
  q : ContinuousAt (fun i => (p i).q) x
  C : ContinuousAt (fun i => (p i).C) x
  e : ContinuousAt (fun i => (p i).e) x
  j : ContinuousAt (fun i => (p i).j) x
  center : ContinuousAt m x
  range : Sector (p x)
  mark : (p x).field.eval (m x)=0
  positive : 0<(m x).2
  det : 0<(p x).field.det (m x)

namespace Family
variable (h : Family p m x)
include h
theorem nearby : ∀ᶠ i in 𝓝 x, Sector (p i) ∧ 0<(m i).2 := by
  filter_upwards [h.A.tendsto.eventually_const_lt h.range.A,h.q.tendsto.eventually_const_lt h.range.q,
    h.q.tendsto.eventually_lt_const h.range.top,h.center.snd.tendsto.eventually_const_lt h.positive]
    with i u v t z using ⟨⟨u,v,t⟩,z⟩

theorem t : ContinuousAt (fun i => (p i).t) x := by
  have hq := h.q
  have ht := h.range.q
  unfold Params.t;fun_prop (disch := positivity)

theorem k : ContinuousAt (fun i => (p i).k) x := continuousAt_const.sub h.q

theorem slopes (s : Bool) :
    ContinuousAt (fun i => lesser s (p i)) x ∧ ContinuousAt (fun i => greater s (p i)) x := by
  have hn : ContinuousAt (fun i => (p i).γ) x :=
    (h.q.mul (continuousAt_const.add h.q)).mul (h.t.pow 2)
  have hr : ContinuousAt (fun i => ChamberForceEnvelope.right (p i)) x := h.k.neg.mul h.C
  cases s
  · exact ⟨hr,hn⟩
  exact ⟨hn,hr⟩

theorem R {f : X→ℝ} (hf : ContinuousAt f x) (hx : f x≠0) :
    ContinuousAt (fun i => (p i).R (f i)) x := by
  have hA := h.A
  have hq := h.q
  have hC := h.C
  have he := h.e
  have hj := h.j
  have h₀ := h.range.q
  unfold Params.R Params.xNull
  fun_prop (disch := positivity)

theorem scale : ContinuousAt (fun i => ChamberForceEnvelope.B (p i)) x :=
   (h.slopes true).1.abs.max (h.slopes true).2.abs

theorem majorant : ContinuousAt (fun i => ChamberForceEnvelope.K (p i)) x := by
  have hA := h.A
  have hq := h.q
  have hC := h.C
  have hk := h.k
  have h₀ := h.range.A
  have h₁ := h.range.k
  have h₂ := h.range.q
  have ht := h.R h.A h₀.ne'
  have hu := h.R (f:=fun _ => -1) continuousAt_const (by norm_num)
  have hv := h.scale
  have hs : ContinuousAt (fun i => Saddle.S (p i) (p i).A) x :=
    h.A.rpow h.k (Or.inl h₀.ne')
  unfold ChamberForceEnvelope.K ChamberForceEnvelope.key ChamberForceEnvelope.U ChamberForceEnvelope.V
    Params.α Params.β Params.θ Saddle.F Saddle.K
  fun_prop (disch := positivity)

theorem fixed (hg : Gap (lesser s (p x)) (greater s (p x)) c d) :
    (∀ᶠ i in 𝓝 x, Gap (lesser s (p i)) (greater s (p i)) c d) ∧
    ContinuousAt (fun i => start s (p i) c d) x := by
  obtain ⟨hl,hu⟩ := h.slopes s
  constructor
  · filter_upwards [hl.tendsto.eventually_lt_const hg.lower,hu.tendsto.eventually_const_lt hg.upper]
     with i a b using ⟨hg.inner,hg.outer,hg.lift,a,b⟩
  exact continuousAt_const.add (h.majorant.div
    ((continuousAt_const.sub hl).min (hu.sub continuousAt_const))
    (lt_min (sub_pos.mpr hg.lower) (sub_pos.mpr hg.upper)).ne')

theorem levels {N : X → ℝ} (hf : ContinuousAt N x) (hp : 0≤N x) :
    ContinuousAt (fun i => small (p i) (N i)) x ∧
    ContinuousAt (fun i => large (p i) (N i)) x := by
  have hA := h.range.A
  have hk := h.range.k
  have hs : ContinuousAt (fun i => Saddle.S (p i) (2*(p i).A)) x :=
    (continuousAt_const.mul h.A).rpow h.k (Or.inl (show 2*(p x).A≠0 by positivity))
  exact ⟨h.A.div (continuousAt_const.mul (continuousAt_const.add hf)) (show 2*(1+N x) ≠0 by positivity),
     (hs.add ((continuousAt_const.mul h.k).mul hf)).rpow (h.k.inv₀ hk.ne')
      (Or.inl (ChamberHeightBounds.upper_base h.range hp).ne')⟩

end Family
namespace Family
variable (h : Family p m x)
include h
open ChamberFlightLocation (wing limit span)
open ChamberFlightCore (cutoff cap stretch drop)

theorem lowtime {a b N : X→ℝ} (hl : ContinuousAt a x) (hu : ContinuousAt b x) (hf : ContinuousAt N x)
    (ha : 0<a x) (hb : 0<b x) (hr : 0<r) (hv : 0<v) :
    ContinuousAt (fun i => cap (p i) (m i) (a i) (b i) r v (N i)) x := by
  have hA := h.A
  have ha' := h.range.A
  have ht := h.t
  have hq := h.range.q
  have hw : 0 < (p x).t := by unfold Params.t;positivity
  have hm := h.center.snd
  have hm' := h.positive
  unfold cap cutoff stretch drop
  fun_prop (disch := positivity)

theorem times {N : X → ℝ} (hf : ContinuousAt N x) (hp : 0<N x) (hc : c<d)
    (hd : ChamberFlightTail.Low d) (hr : 0<r) (hv : 0<v) :
    ContinuousAt (fun i => stop (p i) (m i) r v (N i) c d) x ∧
    ContinuousAt (fun i => limit (p i) (m i) r v (N i) c d) x := by
  obtain ⟨hl,hu⟩ := h.levels hf hp.le
  have hL : ContinuousAt (fun i => wing (p i) (m i) r v (N i)) x :=
    h.lowtime hl hu hf (ChamberHeightBounds.lower_pos h.range hp.le)
     (ChamberHeightBounds.upper_pos h.range hp.le) hr hv
  have hB := h.scale
  have hK := h.majorant
  have he := ChamberFlightBound.delta_pos hd hc
  have ht := sub_pos.mpr hc
  have hd' := hd.1
  have hs : ContinuousAt (fun i => stop (p i) (m i) r v (N i) c d) x := by
    unfold stop ChamberFlightBound.cap ChamberFlightBound.energyCap ChamberFlightTail.timeCap
      ChamberForceEnvelope.bound
    fun_prop (disch := positivity)
  have hU := stop_pos (p:=p x) (m:=m x) hp r v c d
  refine ⟨hs,?_⟩
  unfold limit
  fun_prop (disch := positivity)

theorem broad {Y : X → ℝ} (hy : ContinuousAt Y x) :
    ContinuousAt (fun i => span (p i) (Y i)) x := by
  have hA := h.A
  have he := h.e
  have hj := h.j
  have hq := h.q
  have hC := h.C
  have h₀ := h.range.q
  unfold span
  fun_prop (disch := positivity)

open ChamberFlightPeriod (periodBound speedDen)
theorem seconds {W T : X→ℝ} (hw : ContinuousAt W x) (ht : ContinuousAt T x) (hx : 0 ≤ W x)
    (hr : 0<r) (hv : 0<v) (hδ : 0<δ) (ha : δ < (p x).A) :
    ContinuousAt (fun i => periodBound (p i) (W i) δ
      (r/speedDen (p i) (m i) (W i) ((p i).A-δ) ((p i).A+δ) v) δ (T i)) x := by
  have hA := h.A
  have he := h.e
  have hj := h.j
  have hq := h.q
  have hC := h.C
  have ht' := h.t
  have hm := h.center.fst
  have hu := sub_pos.mpr ha
  have hb := add_pos h.range.A hδ
  have hz := ChamberFlightPeriod.speedDen_pos (m:=m x) (p:=p x) hx hu hb hv
  have hs : ContinuousAt (fun i => speedDen (p i) (m i) (W i) ((p i).A-δ) ((p i).A+δ) v) x := by
    unfold speedDen ChamberFlightPeriod.slopeBound
    fun_prop (disch := positivity)
  unfold periodBound ChamberFlightPeriod.potentialBound ChamberFlightPeriod.offsetBound
  fun_prop (disch := positivity)
end Family

namespace Family
variable (h : Family p m x)
include h

theorem sides (s : Bool) {N : X→ℝ} (hf : ContinuousAt N x) (hp : 0≤N x) :
    ContinuousAt (fun i => lower s (p i) (N i)) x ∧
    ContinuousAt (fun i => upper s (p i) (N i)) x := by
  obtain ⟨ha,hb⟩ := h.levels hf hp
  cases s
  · exact ⟨ha,h.A⟩
  exact ⟨h.A,hb⟩

theorem modulus (hz : Clear s (p x) (m x)) {N : X → ℝ}
    (hf : ContinuousAt N x) (hp : 0≤N x) :
    ∃ δ v : ℝ, 0<δ ∧ 0<v ∧ δ<(p x).A ∧
    ∀ᶠ i in 𝓝 x, (p i).field.eval (m i)=0 →
      δ<(p i).A ∧ ∀ y∈Icc (lower s (p i) (N i)-δ) (upper s (p i) (N i)+δ),
      v*|y-(m i).2| ≤ |(p i).R y| := by
  let a := fun i => lower s (p i) (N i)
  let b := fun i => upper s (p i) (N i)
  obtain ⟨ha,hh,ht⟩ := interval s h.range hp
  obtain ⟨hl,hu⟩ := h.sides s hf hp
  obtain ⟨l,u,v,h₀,hla,hbu,hv,he⟩ :=
    ChamberFlightPeriod.uniform_modulus p m x h.A h.q h.C h.e h.j h.center h.range.range.2.2.2
      h.mark h.positive.ne' h.det.ne' ha (hh.trans ht) (ChamberFlightGap.clear h.range hp hz)
  obtain ⟨δ,hδ,hd⟩ := exists_between (lt_min (sub_pos.mpr hla) (sub_pos.mpr hbu))
  have h₁ : l+δ<a x := by
    have hh' := hd.trans_le (min_le_left _ _)
    change δ<a x-l at hh'
    linarith only [hh']
  have h₂ : b x<u-δ := by
    have hh' := hd.trans_le (min_le_right _ _)
    change δ<u-b x at hh'
    linarith only [hh']
  have h₃ : δ<(p x).A := (lt_add_of_pos_left δ h₀).trans_le (h₁.le.trans hh)
  refine ⟨δ,v,hδ,hv,h₃,?_⟩
  filter_upwards [hl.tendsto.eventually_const_lt h₁, hu.tendsto.eventually_lt_const h₂,
    h.A.tendsto.eventually_const_lt h₃,he] with i hx hy hw hr hm
  exact ⟨hw,fun y h' => hr hm _ ⟨by linarith only [hx,h'.1],by linarith only [hy,h'.2]⟩⟩
end Family

open ChamberFlightRadius (diameterPair)
open FourCycles.Saddle (TwoArcs)
open ChamberFlightGap (period width)

def rectangle (a b w : ℝ) : Set Plane := Icc (-w) w ×ˢ Icc a b

/-- There need be no periodic orbit at the limiting parameter. -/
theorem uniform (h : Family p m x) {D : ℝ} (hD : 0 < D)
    (hs : lesser s (p x)<greater s (p x)) (hz : Clear s (p x) (m x)) :
    ∃ a b w T : ℝ, 0<a ∧ ∀ᶠ i in 𝓝 x, (p i).field.eval (m i)=0 →
    ∀ (Γ : Orbit) (P : ℝ→ℝ) (u : ℝ), Γ ⊆ upperHalfPlane →
      ReturnAt (p i).field Γ P u → timeOrder s (deriv P u) →
      ((p x).field.trace (m x) = 0 → diameterPair Γ D) →
      Γ ⊆ rectangle a b w ∧ ∃ L : Loop (p i).field, range L.z=Γ ∧
      ∃ t : TwoArcs (p i) L, t.c-t.a≤T := by
  obtain ⟨c,d,g⟩ := thresholds h.range hs
  let M := fun i => start s (p i) c d
  have hM : 0<M x := zero_lt_one.trans (ChamberForceEnvelope.begin_pos h.range g)
  obtain ⟨hg,hmc⟩ := h.fixed g
  change ContinuousAt M x at hmc
  obtain ⟨δ,v,hδ,hv,hA,hmo⟩ := h.modulus hz hmc hM.le
  obtain ⟨r,hr,hR⟩ := ChamberFlightRadius.uniform p m x h.A h.q h.C h.e h.center h.mark h.det hD
  let H := fun i => stop (p i) (m i) r v (M i) c d
  have hH : 0<H x := stop_pos hM r v c d
  obtain ⟨hh,hl⟩ := h.times hmc hM g.lift g.outer hr hv
  change ContinuousAt H x at hh
  let a := fun i => small (p i) (H i)
  let b := fun i => large (p i) (H i)
  let W := fun i => width (p i) (m i) r v (M i) c d
  let U := fun i => period (p i) (m i) r v (M i) c d δ
  obtain ⟨ha,hb⟩ := h.levels hh hH.le
  change ContinuousAt a x at ha
  change ContinuousAt b x at hb
  have hx : 0<a x := ChamberHeightBounds.lower_pos h.range hH.le
  have hy : 0<b x := ChamberHeightBounds.upper_pos h.range hH.le
  have hw' : 0≤W x := zero_le_one.trans (ChamberFlightLocation.span_unit h.range hy.le)
  have hw : ContinuousAt W x := h.broad hb
  have hu : ContinuousAt U x := h.seconds hw hl hw' hr hv hδ hA
  refine ⟨a x/2,b x+1,W x+1,U x+1,half_pos hx,?_⟩
  filter_upwards [hg,h.nearby,hmo,hR,ha.tendsto.eventually_const_lt (half_lt_self hx),
    hb.tendsto.eventually_lt_const (lt_add_one _),hw.tendsto.eventually_lt_const (lt_add_one _),
    hu.tendsto.eventually_lt_const (lt_add_one _)] with i gi hi hv' hr' hai hbi hwi hti he Γ P u hΓ hP ht hdiam
  obtain ⟨hf,L,hL,t,htt⟩ := bounds s hi.1 gi he hi.2 hr hv hδ (hv' he).1 hΓ hP ht
    (hr' he _ hP.periodic hdiam) (hv' he).2
  refine ⟨?_,L,hL,t,htt.trans hti.le⟩
  intro z hz'
  obtain ⟨h₁,h₂⟩ := hf hz'
  exact ⟨abs_le.mp (h₂.trans hwi.le),hai.le.trans h₁.1,h₁.2.trans hbi.le⟩

end ChamberFlightCompact
