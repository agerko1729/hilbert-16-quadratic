import JettyTurn261
import JettySplit261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Wire.Flex
open FourCycles
open ChamberTimeIntegral (Column)
open ChamberEndpointVariation (Family move outer Splits)
variable {v:Site} {c:Knot v} {j:ℝ} {a:Site→Plane}
theorem known (c:Knot v) {m:Plane} (he:m=((decode v).xNull ((decode v).A+c.h),(decode v).A+c.h))
    (hj:j^2=1):Nonempty (Rail v m j ((decode v).A-c.M)):=by
  have hd:(-j)^2=1:=by rwa [neg_sq]
  refine ⟨⟨hj,sub_pos.mpr c.positive,sub_lt_self _ c.bottom,by rw [he];exact lt_add_of_pos_right _ c.top,
    ride c j,by simp [ride,c.turn],?_,?_,?_⟩⟩
  · unfold ride;rw [he]
    simpa only [comp_def,neg_mul_neg] using (c.stop (-j) hd).comp tendsto_neg_atBot_atTop
  · intro t _;rw [scaled];exact (c.ode (j*t)).scomp t (hasDerivAt_const_mul j)
  intro t ht
  have h:=c.advance (-j) (-t) hd (neg_pos.mpr ht)
  rw [scaled,Prod.smul_snd,smul_eq_mul];unfold ride
  rw [neg_mul_neg,neg_mul,neg_pos] at h
  exact h
structure Panel (v:Site) (c:Knot v) where
  S:Split v c
  l:Turn S.left
  r:Turn S.right
theorem make (hw:Info v a c) (he:Splits c):Nonempty (Panel v c):=by
  let s:Split v c:=⟨a,hw,(hw.way (j:= -1) (by norm_num)).some,(hw.way (j:=1) (by norm_num)).some,he⟩
  have hq:0<1+2*v.1.1:=hw.bank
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
  p.S.info.solve.and ((tracks p.l p.S.info (by norm_num)).and (tracks p.r p.S.info (by norm_num)))

theorem vanishes {w:Site} (h:p.Rails w) (k:Knot w)
    (he:p.S.a w=((decode w).xNull ((decode w).A+k.h),(decode w).A+k.h)):p.gap w=0:=by
  obtain ⟨hm,⟨l⟩,⟨r⟩⟩:=h
  have hh:=l.equal_turn (known k he (by norm_num: (-1:ℝ)^2=1)).some hm
  have hu:=r.equal_turn (known k he (by norm_num: (1:ℝ)^2=1)).some hm
  exact sub_eq_zero.mpr (hh.trans hu.symm)
end Panel
end Chambers.Sct.Jump.Wire.Flex