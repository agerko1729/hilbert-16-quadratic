import CrowdInjectOrbit261
/-! A downward resonance can be moved by adding one linear
coefficient alone. The orbit comparison is made just beyond
the old resonance, before the modified saddle trace vanishes. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.CrowdPair.Route
theorem Ok.positive {L : Route} {t : ℝ} (h : L.Ok t) : 0<tr (L.F t) (Wheel.peg 1) :=
  h.double.positive (L.saddle _ h.valid) (L.index _ h.valid)
end Chambers.CrowdPair.Route
namespace Chambers.Fence.Crowd
open Wheel SecPair.Base
variable {P : SecPair.Base} {f : Coeff} {s t c : ℝ}

theorem Lobe.no_later (w : Lobe P) (hw : w.path.Works)
    (hd : 0<P.d) (hs : 0<s) (he : tr (P.F s) (Wheel.peg 1)=0) (ht : s<t) : t∉w.path.seen := by
  obtain ⟨u,hu⟩ := hw
  have hpos : 0<tr (P.F u) (Wheel.peg 1) := hu.positive
  have hu' : u<s := by
    by_contra! hn
    have hz := P.chord ⟨hs.le,hn⟩ (by simpa [SecPair.Base.flow] using hd) hpos
    exact hz.ne' he
  rintro ⟨x,K,hK⟩
  have hb : 0<tr (P.F s) (Wheel.peg 1) := (hu.terminal hK hu'.le ht).positive
  exact hb.ne' he


namespace Inject
theorem free_later (w : Lobe P) (hs : 0<s) : ∀ᶠ t in 𝓝[>] s,tangent P t≠0 := by
  by_cases he : tangent P s=0
  · have hk : P.r≠0 := by
      intro hh
      simp [tangent,hh,hs.ne'] at he
      linarith only [w.radial,w.up,he]
    filter_upwards [eventually_mem_nhdsWithin] with t ht hn
    unfold tangent rail at he hn
    apply mul_ne_zero (sub_pos.mpr (show s<t from ht)).ne' hk
    linear_combination s*hn-t*he
  have hc : Continuous (tangent P) := by unfold tangent rail;fun_prop
  exact (hc.continuousAt.eventually_ne he).filter_mono nhdsWithin_le_nhds

theorem enough (w : Lobe P) (hw : w.path.Works) (hd : 0<P.d)
    (hs : s∈Ioo 0 P.stop) (hz : tr (P.F s) (Wheel.peg 1)=0) (hc : 0<c)
    (hn : (next P c).first<0) : Ready (next P c) := by
  have hf : Continuous (fun t=>tr (raised P c t) (Wheel.peg 1)) := by
    simp only [post,P.flow,rail];fun_prop
  have hp : 0<tr (raised P c s) (Wheel.peg 1) := by
    rw [post,hz,zero_add]
    exact mul_pos (mul_pos (add_pos one_pos w.up) hc) (rail_pos w hs)
  have hh : ∀ᶠ t in 𝓝[>] s, t∈Ioo s P.stop := Ioo_mem_nhdsGT hs.2
  obtain ⟨t,⟨ht,hu⟩,hv⟩ := ((hh.and (free_later w hs.1)).and
    ((hf.continuousAt.eventually_const_lt hp).filter_mono nhdsWithin_le_nhds)).exists
  have hq : t∈Ioo 0 P.stop := ⟨hs.1.trans ht.1,ht.2⟩
  rw [←flow_eq w hc.le hq] at hv
  exact (lifted w c).early (gain w hd hc.le) hn (rate_pos w hc.le hq)
    (pos_of_mul_pos_right hv (cost_pos w hc.le hq).le)
    (fun he=>w.no_later hw hd hs.1 hz ht.1 (passage w hc.le hq hu he))

theorem down (h : Carry P f) (hd : 0<P.d) (hs : s∈Ioo 0 P.stop)
    (hz : tr (P.F s) (Wheel.peg 1)=0) : Socket f := by
  let w := h.choose
  have hm := h.ready.negative hd
  obtain ⟨t,ht,he⟩ := awake w (w.rightward hd hm.le)
  refine Socket.walk (continuous_next w) ht (by rwa [start]) (by rwa [start]) he.le ?_
  intro c hc
  refine ⟨lifted w c,gain w hd hc.1,fun hn=>?_⟩
  rcases hc.1.eq_or_lt with hh|hh
  · rw [←hh,start];exact h.ready
  exact enough w h.ready.choose_spec hd hs hz hh hn
end Inject

theorem Carry.positive (hw : Carry P f) (hd : 0<P.d) : Socket f := by
  have w:=hw.choose
  rcases le_or_gt 0 P.endTrace with he|he
  · exact hw.first_case hd he
  let T:=fun t=>tr (P.F t) (Wheel.peg 1)
  have hc : Continuous T := by unfold T;simp only [P.flow];fun_prop
  have h₀ : 0<T 0 := by simpa [T,P.flow] using hd
  have h₁ : T P.stop<0 := by unfold T;rw [P.trace_stop];exact mul_neg_of_pos_of_neg P.length he
  obtain ⟨s,hs,ht⟩ := intermediate_value_Icc' P.length.le hc.continuousOn ⟨h₁.le,h₀.le⟩
  exact Inject.down hw hd ⟨hs.1.lt_of_ne (by rintro rfl;exact h₀.ne' ht),
    hs.2.lt_of_ne (by rintro rfl;exact h₁.ne ht)⟩ ht

theorem Carry.nonnegative (hw : Carry P f) (hd : 0≤P.d) : Socket f := by
  let G:=fun t : ℝ => ((P.x+t,P.u),P.2)
  have ht : Tendsto G (𝓝[>] (0:ℝ)) (𝓝 P) := by
    have hc : Continuous G := by unfold G;fun_prop
    have he : G 0=P := by simp [G,SecPair.Base.x,SecPair.Base.u]
    simpa only [he] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  obtain ⟨t,ht,h⟩ := (eventually_mem_nhdsWithin.and (ht.eventually hw.near)).exists
  apply h.positive
  change 0<P.x+t+P.r
  unfold SecPair.Base.d at hd
  linarith only [hd,show 0<t from ht]


end Chambers.Fence.Crowd
