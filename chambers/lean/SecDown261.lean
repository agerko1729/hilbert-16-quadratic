import SecDownRoad261

/-! Every two-orbit interval on the side with positive
initial saddle trace reaches one of the two transverse
sectors. This includes downward resonances and all
simultaneous endpoint degeneracies. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecPair
open Wheel Down
variable {P : Base} {f g : Coeff} {s t : ℝ}

theorem Down.Exit.cont (h : Exit g t) (hg : Resonant g) {u : ℝ} (hu : u∈Icc 0 t) :
    ContinuousAt (fun u => Down.R (Resonant.F g u)) u := by
  rcases hu.2.eq_or_lt with he|he
  · subst u;exact (contR h.closed h.regular).comp (Resonant.cont g).continuousAt
  have hw := h.inside u ⟨hu.1,he⟩
  exact (contR (hg.stay hu.1 hw.focus.le) hw.regular).comp (Resonant.cont g).continuousAt

theorem down (w : P.Valid) (hw : P.Carry f) (hd : 0<P.d)
    (hs : s∈w.path.interval) (hz : tr (P.F s) (peg 1)=0) : Face.reaches f := by
  let g:=P.F s
  obtain ⟨hg,hD,h₀⟩ := initial w hs hz hd hw
  obtain ⟨t,h⟩ := hD.exit hg
  let G:=Resonant.F g
  let J:=fun u => Down.R (G u)
  let T:=fun u => rate (G u)
  have hstart : J 0=P := by unfold J G;rw [Resonant.begin];exact h₀
  have hi (u) (hu : u∈Ico 0 t) : (J u).Ready := by
    rcases hu.1.eq_or_lt with he|he
    · rw [←he,hstart];exact hw.ready
    have h₁ := h.inside u hu
    have h₂ := hg.stay hu.1 h₁.focus.le
    obtain ⟨v,hv,hb⟩ := w.descent hw.ready.choose_spec hd hs hz he h₁.focus.le h₁.regular
    have hd := h₂.sign h₁.regular h₁.slope
    have ht := (h₂.project h₁.regular).2.2.1
    have hq := (h₂.slice h₁.regular).decode.1
    exact hq.early hd h₁.attract hv.1 (Base.stays_before hd ht ⟨hv.1.le,hv.2⟩) (hb.self_of_nhds hq)
  have hb : (J 0).Carry f := by rwa [hstart]
  have hk : ∀ᶠ u in 𝓝[<] t,(J u).Carry f := Base.travel h.pos (fun _ hu => h.cont hg hu) hi hb
  have hc : Tendsto J (𝓝[<] t) (𝓝 (J t)) := (h.cont hg ⟨h.pos.le,le_rfl⟩).tendsto.mono_left nhdsWithin_le_nhds
  have hv : ∀ᶠ u in 𝓝[<] t,0<(J u).d ∧ (J u).first<0 ∧ tr ((J u).F (T u)) (peg 1)=0 := by
    filter_upwards [Ioo_mem_nhdsLT h.pos] with u hu
    have h₁ := h.inside u ⟨hu.1.le,hu.2⟩
    have h₂ := hg.stay hu.1.le h₁.focus.le
    exact ⟨h₂.sign h₁.regular h₁.slope,h₁.attract,(h₂.project h₁.regular).2.2.1⟩
  have hw' := (h.closed.slice h.regular).decode.1
  have he := h.closed.project h.regular
  rcases h.slope.eq_or_lt with hflat|hdec
  · have hd' : (J t).d=0 := by
      change (Angle.view (Resonant.F (P.F s) t)).model.d=0
      rw [he.2.2.2.1,hflat,mul_zero]
    obtain ⟨v,hv',hb⟩ := w.descent hw.ready.choose_spec hd hs hz h.pos (sub_nonneg.mpr h.closed.focus) h.regular
    apply hw'.corner hv'.1 (Base.flat hd' he.1 he.2.2.1) hb
    have hT : ContinuousAt T t := (contRate h.closed h.regular).comp (Resonant.cont g).continuousAt
    have hl : ∀ᶠ u in 𝓝[<] t, v<T u := (hT.eventually_const_lt hv'.2).filter_mono nhdsWithin_le_nhds
    apply hc.frequently
    apply Eventually.frequently
    filter_upwards [hk,hv,hl] with u hu hv hh
    exact ⟨hu,hv.1,Base.stays_before hv.1 hv.2.2 ⟨hv'.1.le,hh⟩⟩
  have hd' := h.closed.sign h.regular hdec
  rcases h.first.eq_or_lt with hedge|hfirst
  · have he : (J t).Edge := ⟨hw',hd',hedge⟩
    exact Face.edge_reaches he (he.limits (hc.frequently ((hv.mono fun _ h => h.2.1).and hk).frequently))
  have hnode : tr (G t) 0^2=4*det (G t) 0 := by
    apply h.closed.focus.eq_of_not_lt
    intro hh
    exact h.endpt ⟨sub_pos.mpr hh,h.regular,hdec,hfirst⟩
  have ht : T t=(J t).stop := (h.closed.slice h.regular).node h.closed.mark hnode
  have hq : tr ((J t).F (T t)) (peg 1)=0 := he.2.2.1
  rw [ht,Base.trace_stop] at hq
  have hp : (J t).Good := ⟨hw',hd',((mul_eq_zero.mp hq).resolve_left (J t).length.ne').ge⟩
  exact hp.cover ((hp.ready hfirst).closes (hc.frequently hk.frequently))

theorem Base.Carry.positive (hw : P.Carry f) (hd : 0<P.d) : Face.reaches f := by
  have w:=hw.choose
  rcases le_or_gt 0 P.endTrace with he|he
  · exact (show P.Good from ⟨w,hd,he⟩).cover hw
  let T:=fun t=>tr (P.F t) (peg 1)
  have hc : Continuous T := by unfold T;simp only [P.flow];fun_prop
  have h₀ : 0<T 0 := by simpa [T,P.flow] using hd
  have h₁ : T P.stop<0 := by unfold T;rw [P.trace_stop];exact mul_neg_of_pos_of_neg P.length he
  obtain ⟨s,hs,ht⟩ := intermediate_value_Icc' P.length.le hc.continuousOn ⟨h₁.le,h₀.le⟩
  exact down w hw hd ⟨hs.1.lt_of_ne (by rintro rfl;exact h₀.ne' ht),
    hs.2.lt_of_ne (by rintro rfl;exact h₁.ne ht)⟩ ht

theorem Base.Carry.nonnegative (hw : P.Carry f) (hd : 0≤P.d) : Face.reaches f := by
  let G:=fun t : ℝ => ((P.x+t,P.u),P.2)
  have ht : Tendsto G (𝓝[>] (0:ℝ)) (𝓝 P) := by
    have hc : Continuous G := by unfold G;fun_prop
    have he : G 0=P := by simp [G,Base.x,Base.u]
    simpa only [he] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  obtain ⟨t,ht,h⟩ := (eventually_mem_nhdsWithin.and (ht.eventually hw.near)).exists
  apply h.positive
  change 0<P.x+t+P.r
  unfold Base.d at hd
  linarith only [hd,show 0<t from ht]

end Chambers.SecPair
