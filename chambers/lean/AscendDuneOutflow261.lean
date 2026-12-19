import AscendDuneCourse261
import AscendDuneFormula261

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
open Duets (Limits Free Stem)
variable {R : ℝ}

namespace Stream
def U₁ (c:Params) := c.C*c.A^2+c.t^2*((1+2*c.q)*c.A-c.k)
def X₁ (c:Params) := (c.A*c.C+c.t^2*(1+c.q))*((1+2*c.q)*c.A-c.k+c.q)
def W₁ (c:Params) := c.k-c.q*c.A
theorem center (h:Sun c):c.A^2*Rock.K c c.A=U₁ c:=by
  have ha:=h.pos
  rw [expand' ha.ne']
  unfold U₁ E₁ D₁ Params.k;field_simp;ring
theorem decrease (h:Sun c) (hy:0<x) (hx:x<y) : y^2*Rock.K c y<x^2*Rock.K c x:=by
  have hp:=hy.trans hx
  have he:=E_pos h
  rw [expand' hp.ne',expand' hy.ne']
  have hi:2*E₁ c/y<2*E₁ c/x:=(div_lt_div_iff_of_pos_left (by positivity) hp hy).mpr hx
  have hr (u) (hu:u≠0):u^2*(c.C+(E₁ c-D₁ c)/u^2+2*E₁ c/u^3)=c.C*u^2+E₁ c-D₁ c+2*E₁ c/u:=by field_simp;ring
  rw [hr _ hp.ne',hr _ hy.ne']
  linarith only [hi,mul_lt_mul_of_neg_left (show x^2<y^2 by nlinarith) h.down]
theorem Course.convex (h:Course c) (hh:U₁ c≤0) (hy:c.A<y) (he:c.R y=0) : slope c y<0:=by
  have hp:=h.pos.trans hy
  have hn:=decrease h.toSun h.pos hy
  rw [center h.toSun] at hn
  have hd:=neg_of_mul_neg_right (hn.trans_le hh) (sq_nonneg y)
  rw [force h.toSun hp.ne'] at he
  have ha:=mul_nonpos_of_nonpos_of_nonneg h.trace (add_pos zero_lt_one h.pos).le
  have hb:P c y-c.β-c.α≤0:=nonpos_of_mul_nonpos_right (a:=y-c.A) (by linarith only [ha,he]) (sub_pos.mpr hy)
  rw [rise h.toSun hp.ne']
  linarith only [hb,mul_neg_of_pos_of_neg (sub_pos.mpr hy) hd]
theorem X_pos (h:Sun c) (hu:0≤U₁ c) (hb:0<W₁ c):0<X₁ c:=by
  have ha:=h.pos
  have hq:=h.left
  have ht:0<c.t^2:=by unfold Params.t;positivity
  unfold U₁ at hu
  unfold W₁ at hb
  unfold X₁
  apply mul_pos
  · apply pos_of_mul_pos_right (a:=c.A) _ h.pos.le
    linarith only [hu,mul_pos ht hb]
  apply pos_of_mul_pos_right (a:=c.t^2) _ ht.le
  linarith only [hu,mul_pos ht hq,mul_neg_of_neg_of_pos h.down (sq_pos_of_pos ha)]

set_option maxHeartbeats 800000 in
theorem derivative_id (h:Sun c) (hy:y≠0) (hx:x=y-c.A) :
    y^3*(W₁ c*slope c y+gauge c)=
      2*c.C*W₁ c*x^3*(x+2*c.A)-X₁ c*x^2*(x+3*c.A)-
      U₁ c*c.A*((2*c.A*c.q+3*c.A+2*c.q+1)*x+c.A*(c.A+1)):=by
  rw [speed h hy,hx]
  have hg:=angle h
  unfold W₁ X₁ U₁ gauge D₁ V₁ E₁
  field_simp
  unfold Params.k at hg ⊢
  linear_combination -y^3*(1+c.A)^2*hg
theorem curved (h:Sun c) (hg:0<gauge c) (hb:0<W₁ c) (hu:0≤U₁ c) (hy:c.A≤y) : slope c y<0:=by
  have hpos:=h.pos.trans_le hy
  have ha:=h.pos
  have hq:=h.left
  let x:=y-c.A
  have hx:0≤x:=sub_nonneg.mpr hy
  have hh:=X_pos h hu hb
  have he:=derivative_id h hpos.ne' (show x=y-c.A from rfl)
  have hd:0< -c.C:=neg_pos.mpr h.down
  have ht:W₁ c*slope c y+gauge c≤0:=by
    apply nonpos_of_mul_nonpos_right (a:=y^3) _ (by positivity)
    rw [he]
    linarith only [show 0≤2*(-c.C)*W₁ c*x^3*(x+2*c.A) by positivity,
      show 0≤X₁ c*x^2*(x+3*c.A) by positivity,
      show 0≤U₁ c*c.A*((2*c.A*c.q+3*c.A+2*c.q+1)*x+c.A*(c.A+1)) by positivity]
  exact neg_of_mul_neg_right (by linarith only [ht,hg]) hb.le
end Stream

end Chambers.Ascend.Dune
