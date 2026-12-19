import ZephyrCliffPush261
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.Dune.Zephyr.Cliff
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open Bautin (model)
open Bautin.Sky (Flight Tent Mismatch)
local notation "ChartZ" => Shelf.Site
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
local notation "Δ" => Duets.D
variable {p c:Params} {f:Coeff} {m z:Plane} {x y t L s:ℝ} {v:ChartZ}
open Skies.Median.Haven.Hazel (pushes bare)
local notation "DataV" => Skies.Median.Haven.Hazel.Data
open Course (Lift)
open Plateau (Permit Head)
variable {k:Base}

open Skies.Median.Haven.Hazel (paceG slopeG axis fitP)
open Basin (Mark)
def alt (v:ChartZ):=Shelf.grade (param v)+((param v).q*(param v).A-(param v).k)*v.2.2.2/(1+(param v).A)
def flux (p:Params) (k:Base):=paceG p (-1,-k.1,-k.2.1,0)-(p.q*p.A-p.k)*k.2.2/(1+p.A)
theorem alt_ct (w:Sun (param v)):ContinuousAt alt v:=by
  have h₁:0<v.2.1:=w.pos
  have h₂:0<v.1.1:=w.left
  have h₃:0<1-v.1.1:=w.k_pos
  unfold alt Shelf.grade Shelf.power Shelf.red Params.θ Params.k Params.t Shelf.form
  dsimp;fun_prop (disch:=positivity)
theorem flux_reg (p:Params):Continuous (flux p):=by unfold flux paceG;dsimp;fun_prop
theorem flux_deriv (h:Air p) (w:Mark p) (k:Base):HasDerivAt (fun t=>alt (path k (codeP p) t)) (flux p k) 0:=by
  let d:DataV:=(-1,-k.1,-k.2.1,0)
  have ha:=slopeG w d
  have he:(fun t=>Shelf.grade (fitP p (Skies.Median.Haven.Hazel.axis p d t)))=(fun t=>Shelf.grade (param (path k (codeP p) t))):=by
    ext t
    simp only [Shelf.grade,Shelf.power,Shelf.red,Params.θ,Params.k,Params.t,fitP,Skies.Median.Haven.Hazel.pack,Basin.form,Skies.Median.Haven.Hazel.axis,d,path,
      Shelf.code,Shelf.form,mul_neg,mul_one,←sub_eq_add_neg]
  rw [he] at ha
  have hi:=hasDerivAt_id' (0:ℝ)
  have hA:=hi.const_sub p.A
  have hz:HasDerivAt (fun t=>((param (path k (codeP p) t)).q*(param (path k (codeP p) t)).A-(param (path k (codeP p) t)).k)*
    (path k (codeP p) t).2.2.2/(1+(param (path k (codeP p) t)).A)) (-((p.q*p.A-p.k)*k.2.2/(1+p.A))) 0:=by
    have h₀:=h.pos
    apply ((((hA.const_mul p.q).sub_const p.k).fun_mul ((hi.mul_const k.2.2).const_sub (codeP p).2.2.2)).fun_div
      (hA.const_add 1) (by simp;positivity)).congr_deriv
    simp only [h.height,sub_zero,zero_mul,mul_zero,one_mul,zero_add]
    field_simp
  apply (ha.fun_add hz).congr_deriv;unfold flux d;ring
theorem flux_zero (w:Head p):flux p (plan p 0 0)<0:=by
  have ht:=w.step
  have ha:=w.pos
  have hz:=w.score
  have hh:flux p (plan p 0 0)= -p.β*(Focused.strength p-5)/((1+p.A)*Plateau.ledge p p.A):=by
    simp only [flux,plan,paceG,zero_mul,mul_zero,zero_div,sub_zero,neg_zero,Plateau.scale,Stream.Rill.drift]
    field_simp
    unfold Ascend.score at hz
    unfold Focused.strength Plateau.ledge Params.k at *
    linear_combination -(2*((1-p.q)*p.A-1-p.q)+(p.q*p.A-(1-p.q)))*hz
  rw [hh];exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos w.away) (sub_pos.mpr w.large)) (by positivity)
end Chambers.Ascend.Dune.Zephyr.Cliff