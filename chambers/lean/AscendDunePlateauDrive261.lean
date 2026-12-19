import AscendDunePlateauPath261
import AscendDuneRillVelocity261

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

open Stream.Rill (swing drift tilt)
namespace Head
variable (h:Head p)
include h
theorem forward:0<scale p:=div_pos (add_pos zero_lt_one h.pos) h.step
theorem travel:scale p*swing p= -1:=by
  have hr:=h.step
  have ha:=h.pos
  rw [Stream.Rill.swing_value h.toSun];unfold scale
  field_simp;unfold ledge;ring
theorem drift_eq (hs:s∈Icc p.A (idx p)):
    slope p s= -scale (point p s)*drift (point p s) (point p s).β:=by
  have hr:=h.here hs.1
  have ha:=h.pos.trans_le hs.1
  have hk:=h.toSun.k_pos
  rw [drift,h.beta hs,angle_eq]
  change slope p s= -((1+s)/ledge p s)*(-p.k*chi p s-depth p s/(1+s))
  unfold slope chi;field_simp;unfold ledge Params.k;ring
theorem response (hs:s∈Icc p.A (idx p)) (hy:y<0)
    (he:Stream.P (point p s) y=(point p s).β) (hg:Rock.K (point p s) y=0):
    slope p s=Stream.Rill.rate p y:=by
  let c:=point p s
  let k:=h.path hs
  have hu:tilt c c.β=0:=k.score
  have hr:=Stream.Rill.response k.toSun c.β hy.ne
  rw [he,sub_self,hu,hg,mul_zero,zero_div,sub_zero,mul_zero,add_zero] at hr
  have hb:drift c c.β=swing c*Stream.Rill.rate p y:=
    sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_left (sub_pos.mpr (hy.trans k.pos)).ne')
  rw [h.drift_eq hs,hb,neg_mul,←mul_assoc,k.travel]
  ring
theorem rateD (hs:s∈Icc p.A (idx p)) (y:ℝ):HasDerivAt
    (fun t=>Stream.P (point p t) y) (Stream.Rill.rate p y+(1+y)*fall p s) s:=by
  have hd:=skyD (h.pos.trans_le hs.1) (h.here hs.1) h.toSun.k_pos
  have ht:=hasDerivAt_id' s
  have hv:=((((ht.const_sub 1).const_mul (1+p.q)).mul_const y).fun_sub (ht.const_mul p.q))
  apply ((hd.fun_add ((hv.const_mul (p.t^2)).div_const (y^2))).const_mul (1+y)).congr_deriv
  unfold Stream.Rill.rate;ring
end Head
end Plateau

end Chambers.Ascend.Dune
