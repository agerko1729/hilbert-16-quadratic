import AscendRoofWall261
import AscendRoofCone261

/-! Untilted middle-return pressure relative to the
opposite wall. Handle ordinary and cubic contacts. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.WideLast
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Variation (κ b₀)
open Bautin.Sky (Flight)
open Joint (pivot)
open Motion (col Q)
variable {p : Params} {E x : ℝ} {h : WideLast p E} {a : Base → Plane}
variable (hp : LargerSide p) (u : Flight h.chart.flipped)
  (ht : 0<h.chart.field.trace h.src) (hr : Cross h.chart h.src x)
  (ha : a h.u=h.src) (hs : AnalyticAt ℝ a h.u)
  (hn : col (h.D a) rad (x,h.u)=0) (h₂ : Q (h.D a) (x,h.u) rad rad=0)

include ht hr ha hs hn in
theorem unturned : col (h.D a) (pivot h.chart 0) (x,h.u)<0 ∧
    (Q (h.D a) (x,h.u) rad rad=0 → 0<Joint.diffAt h.chart (h.D a) (pivot h.chart 0) x) := by
  let r := h.chart
  have hD : AnalyticAt ℝ (gapD r a) (Joint.loc r x) := (physical ha hs hr.ray).1
  have hz : a (base r)=h.src := ha
  have hS : FourCycles.Restoration.slice (gapD r a ∘ Joint.chart r) 0=
      FourCycles.Confinement.delta r.field h.src := by
    funext t
    change gapD r a (Joint.chart r (t,0))=_
    rw [Joint.chart_zero,Joint.loc,gapD,original,hz]
  have hs' : (fun t => h.D a (t,h.u))=FourCycles.Confinement.delta r.field h.src := by
    rw [d_eq,ha]
    rfl
  have he : deriv (FourCycles.Confinement.delta r.field h.src) x=0 := by
    rw [←hs',radial (physical ha hs hr.ray).1.differentiableAt,hn]
  have hα := h.alpha ht hr
  have hi : ChamberClock.admissible r := ⟨h.range.pos,⟨h.range.left,h.range.right⟩,hα.ne⟩
  have hA : r.direction.A≠0 := (Y_wide_first h.box).ne'
  have hoff : (a (base r)).2≠r.A := by
    rw [hz]
    intro hy
    have hu : 0<r.h h.src.2 := (Params.mark_trace (p:=r) h.range.hp h.upper h.zero).symm.trans_gt ht
    rw [hy,Params.h,sub_self,zero_mul,zero_div] at hu
    exact hu.false
  have hv : gapD r a (Joint.loc r x)=0 := by
    rw [Joint.loc,gapD,original,hz]
    exact sub_eq_zero.mpr hr.fix
  obtain ⟨g⟩ := Joint.raw (p:=r) hs (by rw [hz];exact h.upper) (by rw [hz];exact h.zero)
    (by rw [hz];exact hr.ray) hv
  obtain ⟨b⟩ := g.bundle hi hA hoff
  have hk := negκ ht hr
  obtain ⟨G,P,y,hg,_,hy,hv⟩ := middle hr he.ge
  have hc := ChamberSourceVariation.physical_cap (p:=r)
    ⟨h.range.pos,⟨h.range.left,h.range.right⟩,hα⟩ (.inr ⟨h.range.theta,h.box.beta.le⟩) hg hy hv
  let D := gapD r a
  let V := Joint.loc r x
  have h₁ : deriv (FourCycles.Restoration.slice (D ∘ Joint.chart r) 0) x=0 := by rw [hS,he]
  have hB : 0<col D bias V := push ha hs hr hn
  have h₀ : b.s.maps.S r (x,0)=ChamberClock.moment 0 b.s.path := by
    rw [←ChamberClock.signal_zero]
    exact ChamberClock.signal_eq b.s.regular b.s.root
  have hM := ChamberClock.moment_pos hi b.s.ascending 0
  have hq := (ChamberClock.copy.FourCycles.Variation.Regular.neutral b.s.regular hi b.s.root h₁).2
  rw [h₀,Joint.ratio_eq hD.differentiableAt] at hq
  have hq' := (div_eq_iff hB.ne').mp hq
  change col D (Joint.pure r) V=(b₀ r+κ r*ChamberClock.moment 0 b.s.path)*col D bias V at hq'
  have heq : col D (pivot r 0) V=κ r*ChamberClock.moment 0 b.s.path*col D bias V := by
    have he : col D (pivot r 0) V=col D (Joint.pure r) V-b₀ r*col D bias V := by simp [pivot,col]
    rw [he,hq'];ring
  refine ⟨heq.trans_lt (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hk hM) hB),?_⟩
  intro h₂
  have he' : iteratedDeriv 2 (FourCycles.Confinement.delta r.field h.src) x=0 := by
    rw [←hs',radial_two (physical ha hs hr.ray).1,h₂]
  have hQ := (ChamberClock.regular_higher hi (.inr hc) b.s h₁ (hS.symm ▸ he')).2.1
  rw [(Joint.pure_D hD hB.ne').deriv] at hQ
  have hQ' : 0<Joint.diffAt r D (Joint.pure r) x / col D bias V^2 := by
    by_contra! h
    exact hQ.not_ge (div_nonneg_of_nonpos h hk.le)
  have hh := (div_pos_iff_of_pos_right (sq_pos_of_pos hB)).mp hQ'
  change 0<Joint.diffAt r D (pivot r 0) x
  rw [show Joint.diffAt r D (pivot r 0) x=Joint.diffAt r D (Joint.pure r) x by
    simp [Joint.diffAt,pivot,col,Q];ring]
  exact hh

end Chambers.Ascend.WideLast