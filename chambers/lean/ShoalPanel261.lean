import ShoalRail261

/-! The circuit event in a split well is one analytic equation. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
variable {p:Params}
open ChamberTimeIntegral (Column)
open ChamberEndpointVariation (outer Splits)
variable (X:Column)
structure Fork (v:Site) (c:Knot v) where
  a:Site→Plane
  info:Deck v a c
  left:Way a c (-1)
  right:Way a c 1
  law:Splits c
theorem construct {m:Plane} (h:North v m) (hw:High (decode v)) (hc:(decode v).A+c.h=m.2)
    (he:Splits c):Nonempty (Fork v c):=by
  obtain ⟨a,ha⟩:=deck h hw hc
  exact ⟨⟨a,ha,(ha.way (j:= -1) (by norm_num)).some,(ha.way (j:=1) (by norm_num)).some,he⟩⟩

namespace Fork
variable (s:Fork v c)
def gap (w:Site):=s.left.height w-s.right.height w
theorem analytic:AnalyticAt ℝ s.gap v:=s.left.analytic.sub s.right.analytic
theorem zero:s.gap v=0:=by simp [gap,s.left.zero,s.right.zero,ride]
theorem derivative (X:Column):HasDerivAt (s.gap ∘ walk v X) (outer c X) 0:=by
  have hj:(-1:ℝ)^2=1:=by norm_num
  have hk:(1:ℝ)^2=1:=by norm_num
  have hm:∀ t∈Ici (0:ℝ),(-1:ℝ)*t≤0:=by intro t ht;simpa using ht
  have hn:∀ t∈Iic (0:ℝ),(1:ℝ)*t≤0:=by intro t ht;simpa using ht
  have h₁:Tendsto (fun t:ℝ=>(-1:ℝ)*t) atTop atBot:=by simpa using tendsto_neg_atTop_atBot (G:=ℝ)
  have h₂:Tendsto (fun t:ℝ=>(1:ℝ)*t) atBot atBot:=by simp only [one_mul];exact tendsto_id
  have hh:=(s.law X _ _ (bounded s.left X hj hm h₁) (bounded s.right X hk hn h₂)).2.2
    (hit s.left X hj hm) (hit s.right X hk hn)
  simpa only [read_height,gap,comp_def] using hh
theorem measure (X:Column):fderiv ℝ s.gap v (vector X)=outer c X:=
  (s.analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (walk_deriv v X) (begin_walk v X).symm).unique
    (s.derivative X)
end Fork
structure Board (v:Site) (c:Knot v) where
  S:Fork v c
  l:Wire.Turn S.left
  r:Wire.Turn S.right
theorem make {m:Plane} (h:North v m) (hw:High (decode v)) (hc:(decode v).A+c.h=m.2)
    (he:Splits c):Nonempty (Board v c):=by
  obtain ⟨s⟩:=construct h hw hc he
  have hq:0<v.1.1:=hw.mode.2.2.1
  exact ⟨⟨s,(Wire.turn s.left (by norm_num) hq).some,(Wire.turn s.right (by norm_num) hq).some⟩⟩
namespace Board
variable (p:Board v c)
def gap (w:Site):=p.l.height w-p.r.height w
theorem zero:p.gap v=0:=by simp [gap,p.l.value,p.r.value]
theorem analytic:AnalyticAt ℝ p.gap v:=p.l.analytic.sub p.r.analytic
theorem derivative:fderiv ℝ p.gap v=fderiv ℝ p.S.gap v:=by
  change fderiv ℝ (p.l.height-p.r.height) v=fderiv ℝ (p.S.left.height-p.S.right.height) v
  rw [fderiv_sub p.l.analytic.differentiableAt p.r.analytic.differentiableAt,
    fderiv_sub p.S.left.analytic.differentiableAt p.S.right.analytic.differentiableAt,p.l.derivative,p.r.derivative]
theorem measure (X:Column):fderiv ℝ p.gap v (vector X)=outer c X:=by rw [p.derivative,p.S.measure]
def Rails (w:Site):= North w (p.S.a w) ∧ Nonempty (Rail w (p.S.a w) (-1) (p.l.height w)) ∧
    Nonempty (Rail w (p.S.a w) 1 (p.r.height w))
theorem rails:∀ᶠ w in 𝓝 v,p.Rails w:=
  p.S.info.solve.and ((turning p.l p.S.info (by norm_num)).and (turning p.r p.S.info (by norm_num)))
theorem exact_event {w:Site} (h:p.Rails w) (hw:High (decode w)):circuit (F w) ↔ p.gap w=0:=by
  obtain ⟨hm,⟨l⟩,⟨r⟩⟩:=h
  constructor
  · intro he;exact sub_eq_zero.mpr (circuit_height hw hm r l he).symm
  intro he
  have hh:p.l.height w=p.r.height w:=sub_eq_zero.mp he
  rw [hh] at l
  exact circuit_of_curl hm.toCrest (joining r l)
end Board

theorem event {u:Site} {f:Coeff} (h:Bed f u) (hv:v∈shell f u) (he:circuit (F v)):
    ∃ c:Knot v,∃ p:Board v c,0<fderiv ℝ p.gap v B.2 ∧
      ∀ᶠ w in 𝓝 v,High (decode w) → (circuit (F w) ↔ p.gap w=0):=by
  obtain ⟨m,hm,c,hh,hc⟩:=h.knot hv he
  obtain ⟨p⟩:=make hm (h.well hv) hh hc.2.1
  refine ⟨c,p,?_,p.rails.mono fun _ hw hs=>p.exact_event hw hs⟩
  change 0<fderiv ℝ p.gap v (vector ChamberTimeIntegral.jDir)
  rw [p.measure];exact hc.2.2.1

end Chambers.Sct.Jump.Shoal
