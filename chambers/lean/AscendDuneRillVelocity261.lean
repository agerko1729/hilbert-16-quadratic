import AscendDuneRillForbid261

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

namespace Stream.Rill
open FourCycles Confinement Restoration One.Stable
open Arch.Arc.Loom
variable {p:Params} {s t:ℝ} {v:Shelf.Site}

open FourCycles.Variation (b₀)
def fitline (p:Params) (d:Base) (x:ℝ):=base (body p (line p d x))
def ed (p:Params) (d:Base):= -(p.C+(1+p.q)*p.t^2)*d.1-d.2.1
def jd (p:Params) (d:Base):=d.2.2-(2*p.C*p.A+p.e)*d.1-p.A*ed p d
def speedF (p:Params) (d:Base):Base:=(d.1,ed p d,jd p d)
theorem startF (h:Sun p) (d:Base):fitline p d 0=base p:=by simp [fitline,body_read h]
theorem mapF (p:Params) (d:Base) (t:ℝ):
    Arch.Arc.Loom.map p (fitline p d t)=street p d t:=by
  change codeP (body p (line p d t))=_
  rw [record];rfl
theorem derivative (h:Sun p) (d:Base):HasDerivAt (fitline p d) (speedF p d) 0:=by
  let A:=fun x:ℝ=>p.A+x*d.1
  let e:=fun x:ℝ=>(p.C+(1+p.q)*p.t^2)*(1-A x)-(total p+x*d.2.1)
  let j:=fun x:ℝ=>(1+p.q)*p.t^2-A x*(p.C*A x+e x)+(H p+x*d.2.2)
  have hh:fitline p d=(fun x=>(A x,e x,j x)):=rfl
  have hz:e 0=p.e:=by have he:=congrArg (fun u:Base=>u.2.1) (startF h d);rwa [hh] at he
  have hv (a b:ℝ):HasDerivAt (fun x:ℝ=>a+x*b) b 0:=by
    simpa using ((hasDerivAt_id' 0).mul_const b).const_add a
  have ha:HasDerivAt A d.1 0:=hv ..
  have he:HasDerivAt e (ed p d) 0:=by
    apply (((ha.const_sub 1).const_mul _).fun_sub (hv _ _)).congr_deriv
    unfold ed;ring
  have hj:HasDerivAt j (jd p d) 0:=by
    apply (((ha.fun_mul ((ha.const_mul p.C).fun_add he)).const_sub _).fun_add (hv _ _)).congr_deriv
    simp only [hz,A,zero_mul,add_zero,jd]
    ring
  rw [hh];exact ha.prodMk (he.prodMk hj)
theorem e_value (h:Sun p):p.e=(p.C+(1+p.q)*p.t^2)*(1-p.A)-total p:=by
  rw [p.interpolate_e h.pos h.bank.ne'];unfold total;ring
theorem j_value (h:Sun p):p.j=(1+p.q)*p.t^2-p.A*(p.C*p.A+p.e)+H p:=by
  have he:=height_eq h.range
  unfold Ascend.height Ascend.ceiling base at he
  dsimp at he
  unfold H;linarith only [he]
theorem swing_eq (h:Sun p):swing p=p.direction.A:=by
  rw [swing_value h];unfold Params.direction;dsimp;ring
theorem ed_eq (h:Sun p) (s t:ℝ):ed p (wind p s t)=p.direction.e-s:=by
  have ha:=h.pos
  have hk:=h.k_pos
  have hq:=h.left
  unfold ed wind Params.direction;dsimp only
  rw [e_value h]
  unfold swing drift Params.t Params.θ
  field_simp;unfold Params.k;ring
set_option maxHeartbeats 1400000 in
theorem jd_eq (h:Sun p) (s t:ℝ):jd p (wind p s t)=p.direction.j-b₀ p+t:=by
  have ha:=h.pos
  have hk:=h.k_pos
  have hq:=h.left
  unfold jd
  rw [ed_eq h]
  unfold wind Params.direction b₀ FourCycles.Variation.lam;dsimp only
  rw [j_value h,e_value h]
  unfold climb pitch tilt swing Params.θ Params.t
  field_simp;unfold Params.k;ring
theorem speedF_eq (h:Sun p) (s t:ℝ):
    (0,speedF p (wind p s t))=Joint.pivot p 0 - s • shear + t • bias:=by
  unfold speedF
  rw [ed_eq h,jd_eq h]
  simp [Joint.pivot,Joint.pure,shear,bias,wind,swing_eq h]

end Stream.Rill
end Chambers.Ascend.Dune
