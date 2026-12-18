import SctJumpPeak261

/-! Diverging closed orbits on a symmetric
    local simplicity locus can only accumulate
    on affine saddles for leading degree zero. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Limit
variable {ι : Type*} {l : Ultrafilter ι} {f : Coeff} {F : ι → Coeff}
  {T : ι → ℝ} {x : ℝ → Space} {p : Space} {S : Set Space}

private theorem flip_fixed (hp : p∈fixed f) : p∈fixed (-f):=by
  refine ⟨hp.1,?_⟩
  simpa [hp.2] using smul_compact (-1:ℝ) f p
theorem neg_well_upper {v : Sct.Jump.Site} (h : Sct.Jump.Well (Sct.Jump.decode v)) :
    LocalUpper (-Sct.Jump.F v) Sct.Jump.roof:=by
  have hi:=Node.neg_infinity (Sct.Jump.infinite_good h.mode)
  have hz : fixed (-Sct.Jump.F v)⊆fixed (Sct.Jump.F v):=fun _ he=>by simpa only [neg_neg] using flip_fixed he
  refine ⟨(well_upper h).finite.subset hz,?_⟩
  intro p hp hS hn
  rcases hp.1.2.eq_or_lt with he|hw
  · have hh : p = (p.1,0) := Prod.ext rfl he.symm
    rw [hh] at hp ⊢
    exact Local.equator hi hp
  · have hm : 0≤(affine p).2:=div_nonneg hS hw.le
    have hd:=h.top (finite_zero hw.ne' (hz hp).2).2 hm
    apply Local.interior_of_hyp hp _ (fun h e=>hn ⟨hp,hw,h,e⟩) hw
    rw [←neg_one_smul ℝ (Sct.Jump.F v),smul_det]
    exact mul_ne_zero (by norm_num) hd

namespace limitWithin
variable (hx : limitWithin l F T S x)
include hx
theorem reverse : limitWithin l (fun n => -F n) T S (fun t => x (-t)) := by
  obtain ⟨z,hz,hc⟩ := hx
  exact ⟨fun n t => z n (-t),hz.mono fun _ k => ⟨reverse_orbit k.1,fun t=>k.2 (-t)⟩,fun t => hc (-t)⟩
theorem coords (h : LocalUpper f S) (hc : IsClosed S) (hf : Tendsto F l (𝓝 f)) (ht : Tendsto T l atTop)
    (hp : p∈fixed f) (he : Tendsto x atTop (𝓝 p)) : Nonempty (Local.Coordinates f p):=
  h.localizes _ hp (hc.mem_of_tendsto he (Eventually.of_forall (hx.stays hc)))
    (fun e=>long_nonfocal hf ht hx.toOrbit he e.focus)
theorem next (h : LocalUpper f S) (hc : IsClosed S) (hf : Tendsto F l (𝓝 f)) (ht : Tendsto T l atTop)
    (hp : p∈fixed f) (he : Tendsto x atTop (𝓝 p)) :
    ∃ y,limitWithin l F T S y ∧ Trajectory f y ∧ Tendsto y atBot (𝓝 p):=
  successor_within h.finite (hx.coords h hc hf ht hp he).some hf ht hx he
theorem prev (h : LocalUpper (-f) S) (hc : IsClosed S) (hf : Tendsto F l (𝓝 f)) (ht : Tendsto T l atTop)
    (hp : p∈fixed f) (he : Tendsto x atBot (𝓝 p)) :
    ∃ y,limitWithin l F T S y ∧ Trajectory f y ∧ Tendsto y atTop (𝓝 p):=by
  obtain ⟨u,hu,hu',hu''⟩:=hx.reverse.next h hc hf.neg ht (flip_fixed hp) (he.comp tendsto_neg_atTop_atBot)
  refine ⟨fun t => u (-t),?_,?_,hu''.comp tendsto_neg_atTop_atBot⟩
  · simpa only [neg_neg] using hu.reverse
  simpa only [neg_neg] using Wheel.reverseTrack hu'
theorem knot (h : LocalUpper f S) (hn : LocalUpper (-f) S) (hc : IsClosed S)
    (hf : Tendsto F l (𝓝 f)) (ht : Tendsto T l atTop) (hp : p∈fixed f) (he : Tendsto x atTop (𝓝 p)) :
    saddle f p:=by
  obtain ⟨v,hv,hv',hv''⟩:=hx.next h hc hf ht hp he
  obtain ⟨u,_,hu',hu''⟩:=hv.prev hn hc hf ht hp hv''
  exact Local.saddle_of_both (hx.coords h hc hf ht hp he).some hp.2 hu' hv' hu'' hv''
theorem interior (h : LocalUpper f S) (hn : LocalUpper (-f) S) (hc : IsClosed S) (h₂ : ¬badInfinity f)
    (hl : leadingTag f≠2) (hf : Tendsto F l (𝓝 f)) (ht : Tendsto T l atTop)
    (hp : p∈fixed f) (he : Tendsto x atTop (𝓝 p)) : 0<p.2 := by
  rcases hp.1.2.eq_or_lt with heq|hpos
  swap; exact hpos
  obtain ⟨v,hv,hv',hv''⟩:=hx.next h hc hf ht hp he
  obtain ⟨u,hu,hu',hu''⟩:=hv.prev hn hc hf ht hp hv''
  obtain ⟨a,ha,ha'⟩ := (hu.toOrbit.ends hf ht h.finite).1
  obtain ⟨b,hb,hb'⟩ := (hv.toOrbit.ends hf ht h.finite).2
  obtain ⟨w,hw,_,hw''⟩ := hu.prev hn hc hf ht ha ha'
  have hsa := hw.knot h hn hc hf ht ha hw''
  have hsp := hu.knot h hn hc hf ht hp hu''
  have hsb := hv.knot h hn hc hf ht hb hb'
  have hleft := arc_height h₂ hl ⟨hu',ha',hu''⟩ hsa hsp
  have hright := arc_height h₂ hl ⟨hv',hv'',hb'⟩ hsp hsb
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

end limitWithin
end Chambers.Limit
