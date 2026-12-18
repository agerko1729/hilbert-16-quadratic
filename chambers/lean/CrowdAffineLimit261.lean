import CrowdPolar261
/-! Expanding compactness under a persistent saddle cut, even
when a second focus may be weak. Uses the compactness arguments
of SecExpansion261, SctSaddle261 and SpokeLimit261. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Limit.WithCut
open Chambers.Return
open Fence.Crowd (Cut no_polar_arc)
variable {ι : Type*} {l : Ultrafilter ι} {f : Coeff} {F : ι → Coeff}
  {T : ι → ℝ} {x : ℝ → Space} {p q : Space}
theorem follows (h₁ : SimpleZeros f) (h₂ : ¬badInfinity f)
    (hf : Tendsto F l (𝓝 f)) (ht : Tendsto T l atTop)
    (hx : limitOrbit l F T x) (hp : p ∈ fixed f) (he : Tendsto x atTop (𝓝 p)) :
    ∃ y, limitOrbit l F T y ∧ Trajectory f y ∧ Tendsto y atBot (𝓝 p) := by
  obtain ⟨C⟩ := simple_coordinates h₁ h₂ hp (fun hw => long_nonfocal hf ht hx he hw.focus)
  exact successor_local (simple_finite_fixed h₁ h₂) C hf ht hx he

theorem precedes (h₁ : SimpleZeros f) (h₂ : ¬badInfinity f)
    (hf : Tendsto F l (𝓝 f)) (ht : Tendsto T l atTop)
    (hx : limitOrbit l F T x) (hp : p ∈ fixed f) (he : Tendsto x atBot (𝓝 p)) :
    ∃ y, limitOrbit l F T y ∧ Trajectory f y ∧ Tendsto y atTop (𝓝 p) := by
  have hfin := Wheel.simple_rev h₁
  have hz : p∈fixed (-f) := by
    refine ⟨hp.1,?_⟩
    simpa [hp.2] using smul_compact (-1:ℝ) f p
  obtain ⟨u,hu,hu',hu''⟩ := follows hfin (Node.neg_infinity h₂) hf.neg ht hx.reverse hz
    (he.comp tendsto_neg_atTop_atBot)
  refine ⟨fun t => u (-t),?_,?_,hu''.comp tendsto_neg_atTop_atBot⟩
  · simpa only [neg_neg] using hu.reverse
  simpa only [neg_neg] using Wheel.reverseTrack hu'

theorem finite (hx : limitOrbit l F T x) (h₁ : SimpleZeros f) (h₂ : ¬badInfinity f)
    (hl : angularTag f=1) (hC : ∃p v,Cut f p v) (hf : Tendsto F l (𝓝 f)) (ht : Tendsto T l atTop)
    (hp : p∈fixed f) (he : Tendsto x atTop (𝓝 p)) : 0<p.2 := by
  rcases hp.1.2.eq_or_lt with heq|hpos
  swap; exact hpos
  have hfin := simple_finite_fixed h₁ h₂
  obtain ⟨v,hv,hv',hv''⟩ := follows h₁ h₂ hf ht hx hp he
  obtain ⟨u,hu,hu',hu''⟩ := precedes h₁ h₂ hf ht hv hp hv''
  obtain ⟨a,ha,ha'⟩ := (hu.ends hf ht hfin).1
  obtain ⟨b,hb,hb'⟩ := (hv.ends hf ht hfin).2
  obtain ⟨w,hw,hw',hw''⟩ := precedes h₁ h₂ hf ht hu ha ha'
  have hsa := hw.simple_saddle h₁ h₂ hf ht hw'.solution ha hw''
  have hsp := hu.simple_saddle h₁ h₂ hf ht hu'.solution hp hu''
  have hsb := hv.simple_saddle h₁ h₂ hf ht hv'.solution hb hb'
  obtain ⟨_,_,hcut⟩ := hC
  have hleft := no_polar_arc h₂ hl hcut hf hu ⟨hu',ha',hu''⟩ hsa hsp
  have hright := no_polar_arc h₂ hl hcut hf hv ⟨hv',hv'',hb'⟩ hsp hsb
  have hc : Continuous (fun z => -radial f z) := by unfold radial hom;fun_prop
  have hd (z : ℝ→Space) (hz : Trajectory f z) (t : ℝ) :
      HasDerivAt (Prod.snd ∘ z) (-radial f (z t)*(z t).2) t :=
    (hz.W t).congr_deriv (by unfold compact;ring)
  have hA := continuous_snd.continuousAt.tendsto.comp hu''
  have hB := continuous_snd.continuousAt.tendsto.comp hv''
  rw [←heq] at hA hB
  have lo := Barrier.goes_left (hd v hv') hB (hc.continuousAt.tendsto.comp hv'') hright
  have hi := Barrier.goes_right (hd u hu') hA (hc.continuousAt.tendsto.comp hu'') hleft
  have hm := hsp.2.2.resolve_left (fun h => h.1.ne heq)
  exact ((right_ne_zero_of_mul hm.2.ne') (neg_eq_zero.mp (le_antisymm hi lo))).elim


def Expands (f : Coeff) := angularTag f=1 ∧ (∃p v,Cut f p v) ∧ ∀ p, saddle f p → 0<p.2 → 0<divS f p

theorem expanding_impossible (h₁ : SimpleZeros f) (h₂ : ¬badInfinity f) (h₃ : Expands f)
    (hf : Tendsto F l (𝓝 f)) (ht : Tendsto T l atTop)
    (hz : ∀ᶠ n in (l:Filter ι), ∃ z, ClosedOrbit (F n) z (T n) ∧ growth (F n) z (T n)≤1) : False := by
  have hz' : ∀ᶠ n in (l:Filter ι), ∃ x, ClosedOrbit (F n) x (T n) ∧
      ∀ t∈Icc 0 (T n), duration (divS (F n) ∘ x) t≤0 := by
    filter_upwards [hz] with n h
    obtain ⟨z,hz,he⟩ := h
    exact nonexpanding hz he
  obtain ⟨z,hz'⟩ := hz'.choice
  have hz := hz'.mono fun _ h => h.1
  obtain ⟨x,hx,hx'⟩ := Solution.extract (hz.mono fun _ h => h.toTrajectory.solution) hf
  have hh : limitOrbit l F T x := ⟨z,hz,hx'⟩
  obtain ⟨q,hq,he⟩ := (hh.ends hf ht (simple_finite_fixed h₁ h₂)).2
  have hp := h₃.2.2 q (hh.simple_saddle h₁ h₂ hf ht hx hq he) (finite hh h₁ h₂ h₃.1 h₃.2.1 hf ht hq he)
  obtain ⟨c,hc,hc'⟩ := exists_between hp
  obtain ⟨a,ha⟩ := eventually_atTop.mp (he.eventually ((smooth_divS f).continuousAt.eventually_const_lt hc'))
  let r := max 0 a
  have hr : 0≤r := le_max_left ..
  obtain ⟨w,hw⟩ := (disk_compact.image (smooth_divS f)).bddBelow
  have hlow : ∀ t∈Icc 0 r, w-1<divS f (x t) :=
    fun t _ => (sub_lt_self w one_pos).trans_le (hw (mem_image_of_mem _ (hx.mem t)))
  let b := r+(|(w-1)*r|+1)/c
  have hb : r≤b := le_add_of_nonneg_right (by positivity)
  have hhigh : ∀ t∈Icc r b, c<divS f (x t) := fun t h => ha t ((le_max_right ..).trans h.1)
  obtain ⟨n,⟨hn,hprefix⟩,ht,hlo,hhi⟩ := (hz'.and ((ht.eventually (eventually_ge_atTop b)).and
    ((compact_lower hf hz hx' hlow).and (compact_lower hf hz hx' hhigh)))).exists
  have hd := (smooth_divS (F n)).comp hn.toTrajectory.cont
  have h₄ := duration_lower hd hr hlo
  have h₅ := duration_lower hd hb hhi
  have h₆ := hprefix b ⟨hr.trans hb,ht⟩
  have h₇ : c*(b-r)=|(w-1)*r|+1 := by unfold b;rw [add_sub_cancel_left,mul_div_cancel₀ _ hc.ne']
  have h₈ : duration (divS (F n) ∘ z n) 0=0 := by simp [duration]
  linarith only [h₄,h₅,h₆,h₇,h₈,neg_abs_le ((w-1)*r)]

theorem expanding_bound (h₁ : SimpleZeros f) (h₂ : ¬badInfinity f) (h₃ : Expands f) :
    ∃ D : ℝ, ∀ᶠ g in 𝓝 f, ∀ z T, ClosedOrbit g z T → growth g z T≤1 → T < D := by
  have h : ∀ᶠ a : Coeff × ℝ in (𝓝 f ×ˢ atTop), ¬∃ z, ClosedOrbit a.1 z a.2 ∧ growth a.1 z a.2≤1 := by
    apply Filter.mem_iff_ultrafilter.mpr
    intro l hl
    exact Ultrafilter.eventually_not.mpr (fun hh => expanding_impossible h₁ h₂ h₃
      (tendsto_fst.mono_left hl) (tendsto_snd.mono_left hl) hh)
  obtain ⟨P,hP,Q,hQ,h⟩ := eventually_prod_iff.mp h
  obtain ⟨D,hD⟩ := eventually_atTop.mp hQ
  refine ⟨D,hP.mono (fun g hg z T hz hs => ?_)⟩
  exact lt_of_not_ge fun he => h hg (hD T he) ⟨z,hz,hs⟩

theorem pointed_limit (h₁ : SimpleZeros f) (h₂ : ¬badInfinity f) (h₃ : Expands f) (hpw : ¬weak f p)
    (he : ∃ᶠ w : Coeff × Space in 𝓝 (f,p), pointed w.1 w.2) :
    ∃ z T, ClosedOrbit f z T ∧ z 0=p := by
  obtain ⟨D,hD⟩ := expanding_bound h₁ h₂ h₃
  by_contra hn
  apply he
  apply Filter.mem_iff_ultrafilter.mpr
  intro l hl
  apply Ultrafilter.eventually_not.mpr
  intro hh
  obtain ⟨z,hz⟩ := hh.choice
  obtain ⟨T,hT⟩ := hz.choice
  have hf : Tendsto Prod.fst (l:Filter (Coeff × Space)) (𝓝 f) := continuousAt_fst.tendsto.mono_left hl
  have hp : Tendsto Prod.snd (l:Filter (Coeff × Space)) (𝓝 p) := continuousAt_snd.tendsto.mono_left hl
  have hz := hT.mono fun _ h => h.1
  have hd : ∀ᶠ n in (l:Filter (Coeff × Space)), T n∈Icc 0 D := by
    filter_upwards [hT,hf.eventually hD] with n ht hb
    exact ⟨ht.1.pos.le,(hb _ _ ht.1 ht.2.1).le⟩
  obtain ⟨x,hx,hx'⟩ := Solution.extract (hz.mono fun _ h => h.toTrajectory.solution) hf
  have h₀ : x 0=p := tendsto_nhds_unique (hx' 0) (hp.congr' (hT.mono fun _ h => h.2.2.symm))
  have hm := not_stationary_local (fun hv => simple_coordinates h₁ h₂ ⟨hx.mem 0,hv⟩ (by rwa [h₀])) hf hz (hd.mono fun _ h => h.2) hx hx'
  obtain ⟨P,hP⟩ := closed_of_limit hf hz hd hm hx'
  exact hn ⟨x,P,hP,h₀⟩

end Chambers.Limit.WithCut
