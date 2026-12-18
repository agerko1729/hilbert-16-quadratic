import WallRate261
import HoldSlice261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold.Wall.Params
open Chambers.Affine
open Glide (Q I)
variable (p:Params) (z:ℝ)
def alpha (x:Plane):= -x.1*p.slope p.axis.1 x/Affine.sq x
def beta (x:Plane):=p.slope p.axis.2 x-
  ((1-x.1)*x.2-x.1*((p.base z).d*x.1-(p.base z).b*x.2))*p.slope p.axis.1 x/Affine.sq x
def carrier (x:Plane):Plane:=((p.value x*Q (p.base z) x+(I (p.base z) x)^2*p.alpha x)/Rich.den (p.base z) x,
  I (p.base z) x*p.beta z x/Rich.den (p.base z) x)
def vector (x:Plane):=p.carrier z x+act (inv p.axis) (p.row x)
def room (x:Plane):=x≠0 ∧ Rich.den (p.base z) x≠0
variable {p z} {x:Plane}
theorem room.near (h:p.room z x):∀ᶠy in 𝓝 x,p.room z y:=by
  have hc:Continuous (Rich.den (p.base z)):=by unfold Rich.den I Q Glide.T;fun_prop
  exact (eventually_ne_nhds h.1).and (hc.continuousAt.eventually_ne h.2)
theorem room.smooth (h:p.room z x):ContDiffAt ℝ 1 (p.vector z) x:=by
  have hs:= (sq_pos h.1).ne'
  have hh:=h.2
  have h₁:ContDiffAt ℝ 1 (p.slope p.axis.1) x:=(p.smooth_slope p.axis.1).contDiffAt
  have h₂:ContDiffAt ℝ 1 (p.slope p.axis.2) x:=(p.smooth_slope p.axis.2).contDiffAt
  have hv:ContDiffAt ℝ 1 p.value x:=p.smooth_value.contDiffAt
  unfold vector row act carrier alpha beta Affine.sq Rich.den Q I Glide.T at *
  fun_prop (disch:=assumption)
theorem Seed.joint (h:Seed p) (hx:p.room z x):p.label (p.vector z) x:=by
  have hs:= (sq_pos hx.1).ne'
  have hh:=hx.2
  let P:=p.base z
  have he:p.value x=p.alpha x*Q P x+p.beta z x*x.2:=by
    rw [h.parts]
    unfold alpha beta Q Glide.T P
    field_simp;unfold Affine.sq;ring
  have hw:wedge (p.carrier z x) (vel P.W x)=p.value x:=by
    unfold P at *
    rw [Glide.force];unfold wedge Glide.F carrier;dsimp only
    field_simp;unfold Rich.den;rw [he];ring
  have ht:p.frame (p.vector z x)-p.row x=p.frame (p.carrier z x):=by
    unfold vector frame;rw [act_add,act_inv _ _ h.direct.ne',add_sub_cancel_right]
  unfold label
  rw [ht,h.canon z x,show ∀u v:Plane,wedge u (p.g • v)=p.g*wedge u v by intros;simp [wedge];ring]
  unfold frame
  rw [act_wedge,hw,←mul_assoc,value,mul_div_cancel₀ _ (mul_ne_zero h.gt.ne' h.direct.ne')];rfl
theorem Track.lift_bill (h:Track p) (hx:p.room z x):
    p.cost*wedge (p.effect z (p.vector z) x) (vel (p.base z).W x)=p.pay (p.frame x).1:=
  h.bill z (hx.smooth.differentiableAt one_ne_zero) (hx.near.mono (fun _ hq=>h.toCore.toSeed.joint hq))
end Chambers.Sct.Hold.Wall.Params