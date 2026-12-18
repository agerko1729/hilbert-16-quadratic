import SecCarry261
import SecExclude261

/-! The negative-first-sign side of a zero of the first
quantity works whenever the initial saddle trace is positive.
The proof uses nearby clean repellers to bound the last
angle from above, avoiding a higher-order focus calculation. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecPair.Base
open Wheel
variable {P Q : Base} {t : ℝ}

structure Edge (P : Base) : Prop where
  valid : P.Valid
  positive : 0<P.d
  zero : P.first=0

theorem Edge.slope (h : P.Edge) : P.slope≠0 := h.valid.transverse h.positive h.zero.le

theorem Edge.repel (h : P.Edge) : P∈closure repel := by
  have hv := dial_limit P
  rw [h.zero] at hv
  have hv := hv.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  apply mem_closure_of_tendsto hv
  filter_upwards [hv.eventually h.valid.near,self_mem_nhdsWithin] with s hs ht
  exact ⟨hs,h.positive,(dial_first h.slope s).symm ▸ (show 0<s from ht)⟩

theorem Edge.arrive (h : P.Edge) : ∃ᶠ Q in 𝓝 P, Q.first<0 := by
  have hv := dial_limit P
  rw [h.zero] at hv
  apply (hv.mono_left (nhdsWithin_le_nhds (s:=Iio 0))).frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with s hs
  rwa [dial_first h.slope]

theorem Ready.negative (h : P.Ready) (hd : 0<P.d) : P.first<0 := by
  obtain ⟨w,hw⟩ := h
  have he := w.eligible hw
  rcases lt_trichotomy P.first 0 with h|h|h
  · exact h
  · exact (he (show P.Edge from ⟨w,hd,h⟩).repel).elim
  exact (he (subset_closure ⟨w,hd,h⟩)).elim

theorem chord (P : Base) {a b : ℝ} (ht : t∈Icc a b)
    (ha : 0<tr (P.F a) (peg 1)) (hb : 0<tr (P.F b) (peg 1)) : 0<tr (P.F t) (peg 1) := by
  simp only [flow] at ha hb ⊢
  rcases le_total 0 (P.a-P.u+P.x/2*P.d-P.d) with h|h
  · linarith only [ha,mul_nonneg h (sub_nonneg.mpr ht.1)]
  linarith only [hb,mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr ht.2)]

theorem Valid.early (w : P.Valid) (hd : 0<P.d) (hf : P.first<0) (ht : 0<t)
    (hb : 0<tr (P.F t) (peg 1)) (hn : t∉w.path.seen) : P.Ready := by
  refine ⟨w,Route.sufficient (w.starts hf) fun u hu hp => ⟨w.bounded hu,?_⟩⟩
  exact P.chord ⟨hp.le,Route.bound ht hn hu⟩ (by simpa [flow] using hd) hb

theorem Edge.works (h : P.Edge) : ∀ᶠ Q in 𝓝 P,Q.first<0 → Q.Ready := by
  have hc : Continuous (fun z : Base × ℝ => tr (z.1.F z.2) (peg 1)) :=
    Zeros.tr_continuous.comp (contF.prodMk continuous_const)
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<tr (P.F t) (peg 1) := by
    have hz : 0<tr (P.F 0) (peg 1) := by simpa [flow] using h.positive
    exact ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
      ((hc.tendsto (P,0)).eventually (eventually_gt_nhds hz))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,hh⟩ := (eventually_mem_nhdsWithin.and hh).exists
  have hU : ∀ᶠ Q in 𝓝 P, 0<tr (Q.F t) (peg 1) :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually ((hc.tendsto (P,t)).eventually (eventually_gt_nhds hh))
  filter_upwards [h.valid.block ht h.repel,hU,h.valid.near,
    cont_trace.continuousAt.eventually_const_lt h.positive] with Q h₁ h₂ w hd hf
  exact w.early hd hf ht h₂ (h₁ w)

end Chambers.SecPair.Base
