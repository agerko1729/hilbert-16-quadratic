import AscendDuneInflow261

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
theorem middle (h:Sun c) (hl:0≤lo c) (hu:0≤hi c) (hy:y≠0):Rock.L c y≤c.θ :=by
  have hq:=h.left
  have hk:=h.k_pos
  let a:=c.q*(1+c.q)
  let d:=c.k*(1+c.q)*(1-c.A)
  let e:=c.q*c.A*c.k
  have ha:0<a:=by unfold a;positivity
  have hz:d^2-4*a*e= -(c.k*(1+c.q)*lo c*hi c):=by
    unfold d a e lo hi Params.k;ring
  have hs:d^2-4*a*e≤0:=by rw [hz];exact neg_nonpos.mpr (by positivity)
  have hw:(-a*y^2+d*y-e)≤0:=by
    apply nonpos_of_mul_nonpos_right (a:=4*a) _ (by positivity)
    linarith only [hs,sq_nonneg (2*a*y-d)]
  have hr:c.k*y^2*(Rock.L c y-c.θ)=c.t^2*(-a*y^2+d*y-e):=by
    unfold Rock.L a d e Params.θ Params.t
    field_simp;ring
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (hr.trans_le (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hw)) (by positivity))

theorem edge (h:Sun c) (hv:(1-c.A)*y≤0):Rock.L c y≤c.θ :=by
  have hq:=h.left
  have ha:=h.pos
  have hk:=h.k_pos
  have he:(1+c.q)*(1-c.A)*y-c.q*c.A≤0:=by
    linarith only [mul_nonpos_of_nonneg_of_nonpos (add_pos zero_lt_one hq).le hv,mul_pos hq ha]
  have hh:=div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c.t) he) (sq_nonneg y)
  have ht:c.C<c.θ:=by unfold Params.θ;exact lt_add_of_pos_right _ (by positivity)
  unfold Rock.L;linarith only [hh,ht]
theorem wide (h:Sun c) (ha:1≤c.A) : 0≤lo c:=by
  unfold lo Params.k
  linarith only [ha,h.left,mul_pos h.left h.pos]
theorem tight (h:Sun c) (ha:c.A≤1) : 0≤hi c:=by
  unfold hi Params.k
  linarith only [ha,h.left,mul_pos h.left h.pos]
theorem front (h:Sun c) (hl:0≤lo c) (hy:0<y):Rock.L c y≤c.θ :=by
  rcases le_total c.A 1 with hs|hs
  · exact middle h hl (tight h hs) hy.ne'
  exact edge h (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hy.le)
theorem rear (h:Sun c) (hr:0≤hi c) (hy:y<0):Rock.L c y≤c.θ :=by
  rcases le_total 1 c.A with hs|hs
  · exact middle h (wide h hs) hr hy.ne
  exact edge h (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs) hy.le)
theorem Course.level (h:Course c) (hl: -1≤y) (hu:y≤c.A) (hw:Rock.L c y≤c.θ) : P c y<c.β :=by
  unfold P
  linarith only [mul_le_mul_of_nonneg_left hw (show 0≤1+y by linarith),h.margin,h.trace,
    mul_le_mul_of_nonneg_left hu h.turn]
theorem Course.inside (h:Course c) (hl: -1≤y) (hu:y<c.A) (hn:y≠0) (hw:P c y<c.β) : 0<c.R y:=by
  rw [force h.toSun hn]
  exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg h.trace (by linarith)).trans_lt
    (mul_pos_of_neg_of_neg (sub_neg.mpr hu) (sub_neg.mpr hw)))
theorem Course.lower (h:Course c) (hr:0≤hi c) (hl: -1≤y) (hu:y<0) : 0<c.R y :=
  h.inside hl (hu.trans h.pos) hu.ne (h.level hl (hu.trans h.pos).le (rear h.toSun hr hu))
theorem Course.upper (h:Course c) (hr:0≤lo c) (hl:0<y) (hu:y<c.A) : 0<c.R y :=
  h.inside (by linarith) hu hl.ne' (h.level (by linarith) hu.le (front h.toSun hr hl))
end Stream

end Chambers.Ascend.Dune
