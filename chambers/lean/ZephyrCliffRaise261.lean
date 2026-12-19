import ZephyrCliffForbid261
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

open Course (Lift pace)
open Bautin.Sky (res off dip)
def raiseH (v:ChartZ) (t:ℝ):ChartZ:=(v.1,v.2.1,v.2.2.1,t)
theorem raise_cont (v:ChartZ):Continuous (raiseH v):=by unfold raiseH;fun_prop
theorem raise_prior (hw:Good (param (raiseH v t))):Prior (raiseH v) t:=by
  apply forbid hw (raise_cont v).continuousAt (0:Base) (fun _=>rfl)
  intro u
  let l:=Braid.tail u hw.toSun
  refine ⟨l,?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs y hy
  rw [show pace (param ∘ raiseH v) 0 t s=0 by simp [pace]]
  have hz:l.load (param (raiseH v t)) 0 y=0:=by
    unfold Lift.load
    simp only [Lift.left,Lift.right,Bautin.Sky.Pull.edited,zero_mul,add_zero]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (u.run_pos hy).ne').symm
  have hh:l.load (param (raiseH v s)) 0 y=l.load (param (raiseH v t)) 0 y+s-t:=by
    unfold Lift.load
    generalize l.left 0 y=i
    generalize l.right 0 y=j
    simp only [Flight.run,res,off,Bautin.Sky.dip,Bautin.Sky.g,Params.k,Shelf.form,raiseH]
    ring
  rw [hh,hz,zero_add];exact sub_neg.mpr hs
theorem scoreH (h:Sun (param v)):
    Ascend.score (param v)=Shelf.grade (param v)+((param v).q*(param v).A-(param v).k)*v.2.2.2/(1+(param v).A):=by
  let c:=param v
  have he:Shelf.red c c.A c.e=c.α+c.β:=by
    unfold Shelf.red;rw [c.interpolate_e h.pos h.bank.ne'];ring
  have hz:c.α= -v.2.2.2/(1+c.A):=by unfold Params.α;rw [height_eq h.range,Shelf.height_form]
  change Ascend.score c=Shelf.grade c+(c.q*c.A-c.k)*v.2.2.2/(1+c.A)
  unfold Ascend.score Shelf.grade Shelf.power
  rw [he,hz];ring
theorem lower_score (h:Open (param v)) (hu:Sun (param (raiseH v t))) (ht:v.2.2.2≤t):
    Ascend.score (param (raiseH v t))≤Ascend.score (param v):=by
  rw [scoreH hu,scoreH h.toSun]
  let c:=param v
  change Shelf.grade c+(c.q*c.A-c.k)*t/(1+c.A)≤Shelf.grade c+(c.q*c.A-c.k)*v.2.2.2/(1+c.A)
  exact add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left ht h.small.le) (add_pos zero_lt_one h.pos).le) _
end Chambers.Ascend.Dune.Zephyr.Cliff