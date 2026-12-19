import AscendDuneLoomEast261
import AscendDuneLoomWall261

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
namespace Arch
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open FourCycles (Params)
open Channel (Drag Hitch)
open Bautin.Sky (Mismatch)
variable {v:Shelf.Site}

open FourCycles.One (largeRadius index)
variable {a b:ℝ}

open Dune.Course (Lift Track pace power coeff transport)
variable {g:ℝ→Params} {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}

namespace Arc
open FourCycles Confinement Restoration One.Stable
open Load (Thread)
variable {b:Positive.Profile} {E:ℝ}

open FourCycles.Variation (κ)
open Motion (col Q)
open Joint (loc)

namespace Loom
open Knit (Key put key)
variable {u w:Shelf.Site} {D:Shelf.Site→ℝ}

namespace Wall
open Bautin.Sky (slope first_sign dual_rail first_weight res_expand)

variable {a:ℝ} {s:ℝ→Plane} {u:Flight p}
local notation "pole" => Bautin.Sky.dip
local notation "N" => Bautin.Sky.slope

structure Level (p:Params) (a:ℝ):Prop where
  start:res p a 0=0
  middle:railB p a=0
  finish:railA p a=0

theorem level (hh:u.firstValue=N u.b):Level p (N u.b):=by
  have hs:res p (N u.b) 0=0:=by rw [first_sign u,hh,sub_self,mul_zero]
  have he:railA p (N u.b)=0:=by rw [u.rail_gap,sub_self,zero_mul]
  refine ⟨hs,?_,he⟩
  have hm:u.tangent=ᶠ[𝓝 1] (fun _=>N u.b):=(eventually_gt_nhds zero_lt_one).mono (fun _ h=>even_line u hh h)
  have hr:deriv u.tangent 1=0:=by rw [hm.deriv_eq];simp
  rw [(u.tangent_rate zero_lt_one).deriv,div_one,Flight.ratioTerm,div_eq_zero_iff] at hr
  have hK:=hr.resolve_right (u.run_pos zero_lt_one).ne'
  rw [even_line u hh zero_lt_one,res_expand,hs,he] at hK
  simpa only [zero_mul,zero_add,mul_one,add_zero] using hK
theorem Level.to_front (h:Level p.flipped a) (w:LargerSide p):Level p a:=by
  have hs:=h.start
  have he:=h.middle
  rw [(dual_rail w _).1,div_eq_zero_iff] at hs
  rw [(dual_rail w _).2,div_eq_zero_iff] at he
  exact ⟨hs.resolve_right (pow_ne_zero 2 w.pos.ne'),neg_eq_zero.mp (he.resolve_right w.pos.ne'),h.finish⟩
theorem Level.pos (h:Level p a) (w:LargerSide p):0<p.k*(1+2*p.q)*a-p.q:=by
  have hq:=w.left
  have hk:0<p.k:=sub_pos.mpr w.right
  have hu:p.C=p.k*a^2-a:=by have hh:=h.finish;unfold railA at hh;linarith only [hh]
  have he:0<(p.k*(1+2*p.q)*a-p.q)*(1+p.q-p.k*(1+2*p.q)*a):=by
    rw [show (p.k*(1+2*p.q)*a-p.q)*(1+p.q-p.k*(1+2*p.q)*a)= -p.θ*p.k*(1+2*p.q)^2 by
      unfold Params.θ;rw [hu];field_simp;ring]
    have ht:=neg_pos.mpr w.theta
    positivity
  nlinarith only [he,sq_nonneg (p.k*(1+2*p.q)*a-p.q)]

def poly (p:Params) (a:ℝ) (z:Plane):=(z.1-a*z.2-off p)*z.2+pole p
def coeff (p:Params) (a:ℝ) (z:Plane):=(1+p.q)*(z.1-off p)+(1-p.k*a)*z.2
theorem excess (w:LargerSide p) (z:Plane):
    (1+p.q)*p.field.trace z-(1+2*p.q)*coeff p a z=(p.k*(1+2*p.q)*a-p.q)*z.2:=by
  have hq:=w.left
  unfold coeff off Field.trace Params.field Poly.dx Poly.dy
  dsimp;field_simp;ring
theorem Level.derivative (h:Level p a) (w:LargerSide p) (hs:HasDerivAt s (p.field.eval (s t)) t):
    HasDerivAt (poly p a ∘ s) (coeff p a (s t)*poly p a (s t)) t:=by
  have hX:HasDerivAt (fun t=>(s t).1) (p.field.eval (s t)).1 t:=hs.fst
  have hY:HasDerivAt (fun t=>(s t).2) (p.field.eval (s t)).2 t:=hs.snd
  apply (((((hX.fun_sub (hY.const_mul a)).sub_const (off p)).fun_mul hY).add_const (pole p))).congr_deriv
  have hr:res p a (s t).2=0:=by rw [res_expand,h.finish,h.middle,h.start];ring
  have he:(1+2*p.q)*off p=p.A-1:=mul_div_cancel₀ _ (by linarith only [w.left])
  have hv:(1+p.q)*pole p=Bautin.Sky.g p:=mul_div_cancel₀ _ (by linarith only [w.left])
  simp only [Params.field_eval,poly,coeff]
  simp only [res,Params.k] at hr ⊢
  unfold Bautin.Sky.g at hr hv
  linear_combination (s t).2*hr + ((s t).1-a*(s t).2-off p)*(s t).2*he - ((s t).1-a*(s t).2-off p)*hv
end Wall
end Loom
end Arc
end Arch

end Chambers.Ascend.Dune
