import ZephyrWeakCalm261
import AscendDuneRillGuard261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {q0 : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} {b : Bool}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}

open Bautin.Sky (Tent res off g)
local notation "δ₀" => Bautin.Sky.dip
namespace Zephyr
variable {p d:Params} {s w:ℝ}

namespace Lake
open Stream (P)
variable {u a:ℝ}
def root (u:ℝ):= -(1/u)
def mid (p:Params) (u:ℝ):=(1+p.q)/(1+2*p.q-p.q*u)
def F (p:Params) (u a y:ℝ):= -p.C*y^2+p.t^2*u*(((1+2*p.q-p.q*u)*a-(1+p.q))*y+p.q*a)
def rent (p:Params) (u a:ℝ):=(1+root u)*(p.C-p.t^2*((1+p.q)*(1-a)*u+p.q*a*u^2))
def site (p:Params) (v:Plane):=Arch.chart p v.2 (rent p v.1 v.2)
structure Pair (p:Params) (u:ℝ):Prop where
  sun:Sun p
  weak:p.α=0
  unit:u∈Ioo 0 1
  paid:p.β=rent p u p.A
theorem far (hu:u∈Ioo 0 1):root u< -1:=neg_lt_neg ((one_lt_div hu.1).mpr hu.2)
theorem below (hu:u∈Ioo 0 1):root u<0:=(far hu).trans (by norm_num)
theorem balance (hu:0<u) (hy:y≠0):(rent p u p.A-Stream.P p y)*y^2=(y-root u)*F p u p.A y:=by
  rw [sub_mul,←Stream.Rill.Pi_value hy]
  unfold Stream.Rill.Pi Stream.Rill.L rent F root
  field_simp;ring

namespace Pair
variable (h:Pair p u)
include h
theorem force (hy:y≠0):p.R y*y^2=(p.A-y)*(y-root u)*F p u p.A y:=by
  rw [Stream.Rill.force' h.sun hy,Stream.Rill.total,Stream.Rill.H,Stream.start h.sun,h.weak]
  simp only [neg_zero,zero_mul,zero_add,add_zero]
  rw [h.paid,mul_assoc,balance h.unit.1 hy,mul_assoc]
theorem slope_eq (hy:y≠0) (he:y=p.A ∨ y=root u):
    slope p y*y^2=(p.A+root u-2*y)*F p u p.A y:=by
  have hz:p.R y=0:=by
    have hh:=h.force hy
    rcases he with e|e <;> simp only [←e,sub_self,mul_zero,zero_mul] at hh <;>
      exact (mul_eq_zero.mp hh).resolve_right (pow_ne_zero _ hy)
  have hD:DifferentiableAt ℝ (F p u p.A) y:=by unfold F;fun_prop
  have hv: (fun y=>p.R y*y^2) =ᶠ[𝓝 y] (fun y=>(p.A-y)*(y-root u)*F p u p.A y):=
    (eventually_ne_nhds hy).mono (fun _ hy=>h.force hy)
  have ha:= (slope_deriv p hy).mul ((hasDerivAt_id' y).pow 2)
  have hb:= ((((hasDerivAt_id' y).const_sub p.A).mul ((hasDerivAt_id' y).sub_const (root u))).mul hD.hasDerivAt)
  have ht:=ha.unique (hb.congr_of_eventuallyEq hv)
  rw [hz] at ht
  rcases he with e|e <;> simp only [Pi.mul_apply,Pi.pow_apply,←e,sub_self,mul_zero,zero_mul,add_zero] at ht ⊢ <;>
    linarith only [ht]
end Pair
end Lake

end Zephyr
end Chambers.Ascend.Dune
