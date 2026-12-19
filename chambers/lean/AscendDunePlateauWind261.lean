import AscendDunePlateauDrive261
import AscendDuneMesaTravel261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D


namespace Plateau
open Arch.Arc
variable {p:Params} {a b t s:ℝ}
local notation "idx" => FourCycles.One.index

open Stream.Rill (swing drift ed jd climb total)
open FourCycles.Variation (κ b₀)
theorem speed_eq (hg:Sun p) (hr:0<ledge p p.A) (k:ℝ):scale p*(Mesa.kick p (-1) k).1=1:=by
  change scale p*((-1)*p.direction.A+0)=1
  rw [←Stream.Rill.swing_eq hg,Stream.Rill.swing_value hg]
  have ha:=hg.pos
  unfold scale;field_simp;unfold ledge;ring
namespace Head
variable (h:Head p)
include h
theorem zeroH:p.R p.A=0:=by
  have ha:=h.pos
  have hw:=h.zero;unfold Params.α at hw
  exact neg_eq_zero.mp ((div_eq_zero_iff.mp hw).resolve_right (by positivity))
theorem noK:κ p=0:=by unfold κ;rw [h.zeroH];simp
theorem wind:Course.wind p=(swing p,ed p (Stream.Rill.wind p 0 0),jd p (Stream.Rill.wind p 0 0)):=by
  rw [Stream.Rill.swing_eq h.toSun,Stream.Rill.ed_eq h.toSun,Stream.Rill.jd_eq h.toSun]
  unfold Course.wind Bautin.Sky.Press.V;rw [h.noK];simp
theorem wind_eq:Stream.Rill.wind p 0 0=(swing p,drift p p.β,0):=by
  have ht:total p=p.β:=by unfold total;rw [h.zero,zero_add]
  have hv:Stream.Rill.tilt p p.β=0:=h.score
  have hu:Stream.Rill.H p=0:=h.zeroH
  simp [Stream.Rill.wind,climb,ht,hv,hu]
theorem impulse (w:ℝ):scale p • Mesa.kick p (-1) (w/scale p)=
    (1,w*(1-p.A)-(p.C+(1+p.q)*p.t^2)+scale p*drift p p.β,
    -(2*p.C*p.A+p.e)-p.A*(w-(p.C+(1+p.q)*p.t^2)+scale p*drift p p.β)):=by
  have hp:=div_mul_cancel₀ w h.forward.ne'
  apply Prod.ext
  · exact speed_eq h.toSun h.step _
  rw [Mesa.kick,h.wind,h.wind_eq]
  apply Prod.ext
  · change scale p*((-1)*(-(p.C+(1+p.q)*p.t^2)*swing p-drift p p.β)+w/scale p*(1-p.A))=_
    dsimp only
    linear_combination (p.C+(1+p.q)*p.t^2)*h.travel+(1-p.A)*hp
  change scale p*((-1)*(0-(2*p.C*p.A+p.e)*swing p-p.A*(-(p.C+(1+p.q)*p.t^2)*swing p-drift p p.β))
    + -(w/scale p)*p.A)=_
  dsimp only
  linear_combination ((2*p.C*p.A+p.e)-p.A*(p.C+(1+p.q)*p.t^2))*h.travel-p.A*hp
theorem pathD (hs:s∈Icc p.A (idx p)):
    HasDerivAt (fun x=>base (point p x)) (scale (point p s) • Mesa.kick (point p s) (-1) (fall p s/scale (point p s))) s:=by
  let c:=point p s
  let k:=h.path hs
  let e':=fall p s*(1-s)-(c.C+(1+p.q)*p.t^2)+scale c*drift c c.β
  let j':= -(2*c.C*s+c.e)-s*(fall p s-(c.C+(1+p.q)*p.t^2)+scale c*drift c c.β)
  have hd:=depthD (h.pos.trans_le hs.1) (h.here hs.1)
  have hc:HasDerivAt (fun x=>(point p x).C) (fall p s) s:=skyD (h.pos.trans_le hs.1) (h.here hs.1) h.toSun.k_pos
  have ha:=hasDerivAt_id' s
  have he:HasDerivAt (fun x=>(point p x).e) e' s:=by
    apply (((hc.add_const ((1+p.q)*p.t^2)).fun_mul (ha.const_sub 1)).fun_sub hd).congr_deriv
    rw [h.drift_eq hs]
    unfold e' c;ring
  have hj:HasDerivAt (fun x=>(point p x).j) j' s:=by
    apply (((ha.fun_mul ((hc.fun_mul ha).fun_add he)).const_sub ((1+p.q)*p.t^2)).add_const 0).congr_deriv
    unfold e' j' c;ring
  rw [k.impulse]
  exact ha.prodMk (he.prodMk hj)
end Head
end Plateau

end Chambers.Ascend.Dune
