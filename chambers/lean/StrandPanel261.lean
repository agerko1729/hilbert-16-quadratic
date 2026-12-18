import StrandCurl261

/-! The saddle-loop event is exactly the
    zero set of an analytic splitting function
    on the local one-well locus. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Wire
open FourCycles
open ChamberTimeIntegral (Column)
open ChamberEndpointVariation (Family move)

open ChamberEndpointVariation (outer Splits)
variable {v:Site} {c:Knot v}
structure Panel (v:Site) (c:Knot v) where
  S:Split v c
  l:Turn S.left
  r:Turn S.right
theorem make {m:Plane} (h:Crest v m) (hw:Well (decode v)) (hc:(decode v).A+c.h=m.2)
    (he:Splits c):Nonempty (Panel v c):=by
  obtain ⟨s⟩:=build h hw hc he
  have hq:0<v.1.1:=hw.mode.2.2.1
  exact ⟨⟨s,(turn s.left (by norm_num) hq).some,(turn s.right (by norm_num) hq).some⟩⟩
namespace Panel
variable (p:Panel v c)
def gap (w:Site):=p.l.height w-p.r.height w
theorem zero:p.gap v=0:=by simp [gap,p.l.value,p.r.value]
theorem analytic:AnalyticAt ℝ p.gap v:=p.l.analytic.sub p.r.analytic
theorem derivative:fderiv ℝ p.gap v=fderiv ℝ p.S.gap v:=by
  change fderiv ℝ (p.l.height-p.r.height) v=fderiv ℝ (p.S.left.height-p.S.right.height) v
  rw [fderiv_sub p.l.analytic.differentiableAt p.r.analytic.differentiableAt,
    fderiv_sub p.S.left.analytic.differentiableAt p.S.right.analytic.differentiableAt,p.l.derivative,p.r.derivative]
theorem measure (X:Column):fderiv ℝ p.gap v (vector X)=outer c X:=by rw [p.derivative,p.S.measure]
def Rails (w:Site):= Crest w (p.S.a w) ∧ Nonempty (Rail w (p.S.a w) (-1) (p.l.height w)) ∧
    Nonempty (Rail w (p.S.a w) 1 (p.r.height w))
theorem rails:∀ᶠ w in 𝓝 v,p.Rails w:=
  p.S.info.solve.and ((p.l.rail p.S.info (by norm_num)).and (p.r.rail p.S.info (by norm_num)))
theorem exact_event {w:Site} (h:p.Rails w) (hw:Well (decode w)):circuit (F w) ↔ p.gap w=0:=by
  obtain ⟨hm,⟨l⟩,⟨r⟩⟩:=h
  constructor
  · intro he;exact sub_eq_zero.mpr (circuit_height hw hm r l he).symm
  intro he
  have hh:p.l.height w=p.r.height w:=sub_eq_zero.mp he
  rw [hh] at l
  exact circuit_of_curl hm (joining r l)
end Panel

theorem event {u:Site} {f:Coeff} (h:Bed f u) (hv:v∈shell f u) (he:circuit (F v)):
    ∃ c:Knot v,∃ p:Panel v c,0<fderiv ℝ p.gap v B.2 ∧
      ∀ᶠ w in 𝓝 v,Well (decode w) → (circuit (F w) ↔ p.gap w=0):=by
  obtain ⟨m,hm,c,hh,hc⟩:=h.knot hv he
  obtain ⟨p⟩:=make hm (h.well hv) hh hc.2.1
  refine ⟨c,p,?_,p.rails.mono fun _ hw hs=>p.exact_event hw hs⟩
  change 0<fderiv ℝ p.gap v (vector ChamberTimeIntegral.jDir)
  rw [p.measure];exact hc.2.2.1
end Chambers.Sct.Jump.Wire
