import AscendDuneCourseLinear261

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
namespace Course
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open Bautin.Sky (Lee)
open Bautin.Sky.Pull (edited recoil)
variable {u:Flight p} {d:Base} {a r:ℝ} {g:ℝ→Params}
def impact (p:Params) (y:ℝ):=y*(p.q*p.A^2-2*p.A*y+p.k*y^2)/(p.A*(y-p.A)^2)
def coeff (p:Params) (y:ℝ):=
  -(2*p.k*p.A^2+(2*p.q-3)*p.A*y-2*p.q*p.A+(1+2*p.q)*y+2*y^2)/((y-p.A)^2*(1+p.A))
def transport (p:Params) (y:ℝ):=y*(1+y)/((p.A-y)*(1+p.A))
theorem impulse (hp:Sun p) (hk:κ p≤0) (hy:y<p.A) (hh:y<0 ∨ p.q*p.A<(1+p.q)*y):
    0≤κ p*impact p y:=by
  have ha:=hp.pos
  have hq:=hp.left
  have hu:=hp.k_pos
  apply mul_nonneg_of_nonpos_of_nonpos hk
  unfold impact
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  rcases hh with hh|hh
  · exact mul_nonpos_of_nonpos_of_nonneg hh.le (by
      have hv:=mul_nonpos_of_nonneg_of_nonpos ha.le hh.le
      linarith only [hv,mul_nonneg hu.le (sq_nonneg y),mul_nonneg hq.le (sq_nonneg p.A)])
  have hr:=pos_of_mul_pos_right ((mul_pos hq ha).trans hh) (add_pos zero_lt_one hq).le
  apply mul_nonpos_of_nonneg_of_nonpos hr.le
  have hd:=mul_lt_mul_of_pos_left hy (mul_pos hu hr)
  unfold Params.k at *
  linarith only [hd,mul_lt_mul_of_pos_left hh ha]

variable {T Y:ℝ→ℝ}
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem rate (h:Track g (wind (g (T x))) a (T x)) (hp:LargerSide (g (T x)))
    (hT:HasDerivAt T 1 x) (hY:HasDerivAt Y (a*transport (g (T x)) (Y x)) x)
    (hy:Y x≠0) (ha:Y x<(g (T x)).A):
    HasDerivAt (fun r=>(g (T r)).R (Y r))
      (a*(coeff (g (T x)) (Y x)*(g (T x)).R (Y x)+κ (g (T x))*impact (g (T x)) (Y x))) x:=by
  let c:=g (T x)
  let X:=fun r=> -(g (T r)).A*c.t/Y r
  have hA:=h.A.comp x hT
  have he:=h.e.comp x hT
  have hj:=h.j.comp x hT
  have hu:=((hA.fun_neg.mul_const c.t).fun_div hY hy)
  have hr:(fun r=>(g (T r)).R (Y r))=(fun r=>c.q*(X r)^2+(1-(g (T r)).A+Y r)*X r+
      c.C*(Y r)^2+(g (T r)).e*Y r+(g (T r)).j):=by
    funext r
    unfold X Params.R Params.xNull c Params.t
    rw [h.C (T r),h.q (T r)]
    simp only [div_eq_mul_inv,mul_inv_rev];ring
  rw [hr]
  apply (((((hu.fun_pow 2).const_mul c.q).fun_add (((hA.const_sub 1).fun_add hY).fun_mul hu)).fun_add
    ((hY.fun_pow 2).const_mul c.C)).fun_add (he.fun_mul hY) |>.fun_add hj).congr_deriv
  have hA:=hp.pos
  have hq:=hp.left
  have hne:=sub_ne_zero.mpr ha.ne
  have hne':=sub_ne_zero.mpr ha.ne'
  simp only [Function.comp_apply,c,transport,coeff,impact,wind,V,Bautin.Sky.Pull.coef hp,
    Params.direction,b₀,lam,Params.k,Params.R,Params.xNull,Params.t]
  dsimp;field_simp;ring
end Course
end Chambers.Ascend.Dune
