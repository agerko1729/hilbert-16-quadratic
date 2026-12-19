import AscendDuneArchChart261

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

open Shelf (room)
def port (p:Params):=(1+p.q)/p.k
theorem port_pos (h:Sun p):0<port p:=div_pos (add_pos zero_lt_one h.left) h.k_pos
theorem room_id (h:Sun p) (x:ℝ):room p x=p.k*(port p-x):=by
  unfold room port;have he:=h.k_pos;field_simp
def wave (p:Params) (x:ℝ):=(room p x)^2
def unit (p:Params) (x:ℝ):=(wave p x)^(1/(1+p.q):ℝ)*Real.exp (-Real.log x*p.k/(1+p.q))
def width (p:Params) (x:ℝ):=p.θ+(p.β-p.θ)/unit p p.A*unit p x
theorem unit_pos (h:room p x≠0):0<unit p x:=by
  unfold unit wave;positivity
theorem initial (h:room p p.A≠0):width p p.A=p.β:=by
  rw [width,div_mul_cancel₀ _ (unit_pos h).ne'];ring
theorem finish (h:Sun p):width p (port p)=p.θ:=by
  have hq:=h.left
  have he:(1+p.q)⁻¹≠0:=by positivity
  simp [width,unit,wave,room_id h,Real.zero_rpow he]
theorem regular (h:Sun p) (hx:0<x):ContinuousAt (width p) x:=by
  have hp:=h.left
  have hr:Continuous (wave p):=by unfold wave room;fun_prop
  have hs:ContinuousAt (fun x=>wave p x^(1/(1+p.q):ℝ)) x:=hr.continuousAt.rpow_const (.inr (by positivity))
  unfold width unit;fun_prop (disch:=positivity)
theorem rateD (h:Sun p) (hx:0<x) (ht:room p x≠0):
    HasDerivAt (width p) ((1+x)/room p x*(p.k*(p.θ-width p x)/x)) x:=by
  have hq:=h.left
  have hv:HasDerivAt (wave p) (-2*p.k*room p x) x:=by
    apply ((((hasDerivAt_id' x).const_mul p.k).const_sub (1+p.q)).fun_pow 2).congr_deriv
    unfold room;ring
  have hz:wave p x≠0:=pow_ne_zero _ ht
  have ha:=(Real.hasDerivAt_rpow_const (p:=1/(1+p.q)) (.inl hz)).comp x hv
  have hb:=((((Real.hasDerivAt_log hx.ne').neg.mul_const p.k).div_const (1+p.q)).exp)
  apply (((ha.fun_mul hb).const_mul ((p.β-p.θ)/unit p p.A)).const_add p.θ).congr_deriv
  unfold width
  generalize (p.β-p.θ)/unit p p.A=E
  rw [Real.rpow_sub_one hz]
  simp only [unit,Function.comp_apply,Pi.neg_apply]
  generalize (wave p x)^(1/(1+p.q):ℝ)=S
  generalize Real.exp _=T
  unfold wave
  field_simp
  unfold room Params.k
  ring
end Arch
end Chambers.Ascend.Dune
