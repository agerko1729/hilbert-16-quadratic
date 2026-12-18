import StrandStepDry261

/-! Continue a two-orbit label through any
    joint obstruction on the attracting
    order-two weak focus surface. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Fade
open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
open ChamberWeakWall (Wall)
variable {p:Params} {z:Space}
namespace Patch
open RootsChart (coeff cut Smooth cut_smooth)
variable (k:Peak v a) (hq:Quint v) {H:Signed (decode v).field (a v)} (s:Solve H)
variable {X:ℝ} (h:Proper v)
def Direction:=0≤X ∧ (¬circuit (F v) ∨ ∃c:Knot v,∃p:Wire.Panel v c,deriv (p.gap ∘ Route.walk h.1 X) 0<0)
theorem directs:∃ X,Direction (X:=X) h ∧ X≤max 0 (ChamberWeakPath.bound (decode v)):=by
  by_cases hi:circuit (F v)
  · obtain ⟨x,hx,hc⟩:=Route.remove h.1 h.well h.general hi
    exact ⟨x,⟨hx.1.le,.inr hc⟩,hx.2.le.trans (le_max_right ..)⟩
  exact ⟨0,⟨le_rfl,.inl hi⟩,le_max_left ..⟩

namespace Solve
variable (hx:Direction (X:=X) h)
def Entry (f:Coeff) (w:Key):=w∈Border ∧ Outer a (s.map w) (rod w) ∧ Marked f (s.map w)
include k hq hx
theorem avoid:∀ᶠ z:Key×ℝ in 𝓝 (locus v,0),s.Entry f z.1 → 0<z.2 → Dry (s.go X z) →
    Well (decode (s.go X z)) → ¬circuit (F (s.go X z)):=by
  rcases hx.2 with hi|⟨c,p,hp⟩
  · exact ((s.tends k hq X).eventually (k.well.no_circuit hi)).mono fun _ hi _ _ hd _=>hi hd
  filter_upwards [s.lower k hq h p hp,(s.tends k hq X).eventually p.rails,
    continuousAt_fst.eventually ((s.upto k hq).eventually p.withdraws)] with z hl hr hk he ht _ hw hi
  exact ((hl ht).trans (hk he.2.2.1.2.1 _ _ he.2.1)).ne ((p.exact_event hr hw).mp hi)

theorem route:∀ᶠ z:Key×ℝ in 𝓝 (locus v,0),ContinuousAt (s.go X) z ∧ ContinuousAt (F ∘ s.go X) z ∧
    (s.Entry f z.1 → 0<z.2 → Strong (s.go X z) ∧ F (s.go X z)∈U):=by
  filter_upwards [(s.smooth k X).eventually (by simp),(s.tends k hq X).eventually (range_near k.well.mode),
    s.dry k hq h hx.1,s.avoid k hq h hx (f:=f),(step_tends X).eventually (s.regular k hq)]
    with z hh hr hd hc hs
  refine ⟨hh.continuousAt,(works hr.2.2.1).comp hh.continuousAt,fun he ht=>?_⟩
  have hv:=hd he.2.2.1.2.1.opposite ht
  obtain ⟨hi,hu⟩:=hs (step_inside X he.1 ht) hv
  exact ⟨hi,hu (hc he ht hv hi.2.1)⟩

include s in
theorem advance (hl:Label f v):∀ᶠ t in 𝓝[>] (0:ℝ),Label f (tower (rise X (axis v) t)):=by
  obtain ⟨T,hT,he⟩:=Ascend.Motion.duration (s.route k hq h hx (f:=f))
  filter_upwards [Ioo_mem_nhdsGT hT,(s.moves k hq X h.1).filter_mono nhdsWithin_le_nhds] with t ht heq
  have ht':t∈Icc (0:ℝ) T:=⟨ht.1.le,ht.2.le⟩
  have hz:0∈Icc (0:ℝ) T:=⟨le_rfl,hT.le⟩
  have hc:ContinuousAt (fun w:Key=>s.go X (w,t)) (locus v):=
    (he.self_of_nhds _ ht').1.comp (f:=fun w:Key=>(w,t)) (x:=locus v) (continuousAt_id.prodMk continuousAt_const)
  rw [rise_eq X h.1,←heq]
  refine ⟨hl.1,mem_closure_iff_frequently.mpr (hc.tendsto.frequently ?_)⟩
  refine ((s.label k hq hl).and_eventually he).mono ?_
  rintro w ⟨hw,hh⟩
  let L(z:ℝ):=F (s.go X (w,z))
  have h₀:L 0=F (s.map w):=by simp [L]
  have hj:=hw.2.2.2
  have hg:ContinuousOn L (Icc 0 T):=fun s hs=>
    ((hh s hs).2.1.comp (f:=fun t:ℝ=>(w,t)) (x:=s) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hp:=((convex_Icc (0:ℝ) T).isPathConnected ⟨0,hz⟩).image' hg
  have hi:L '' Icc 0 T ⊆ U:=by
    rintro _ ⟨u,hu,rfl⟩
    rcases hu.1.eq_or_lt with he|he
    · rw [←he,h₀];exact hj.target_mem
    exact ((hh _ hu).2.2 hw he).2
  rw [←h₀] at hj
  exact ⟨((hh _ ht').2.2 hw ht.1).1,
    hj.trans ((hp.joinedIn _ (mem_image_of_mem L hz) _ (mem_image_of_mem L ht')).mono hi)⟩
end Solve
end Patch
theorem Label.ascent (hk:Label f (tower z)) (hd:Domain z):
    ∃ X,0≤X ∧ X≤max 0 (ChamberWeakPath.bound (decode (tower z))) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ),Label f (tower (Patch.rise X z t)):=by
  have h:=hk.proper hd
  obtain ⟨a,k⟩:=h.peak
  obtain ⟨H⟩:=(Patch.hasTrace k h.quint).sectionFlow
  obtain ⟨s⟩:=Patch.solve k h.quint H
  obtain ⟨X,hx,hh⟩:=Patch.directs h
  exact ⟨X,hx.1,hh,s.advance k h.quint h hx hk⟩
end Chambers.Sct.Jump.Fade
