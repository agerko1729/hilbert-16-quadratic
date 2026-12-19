import AscendDuneGraphSoft261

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
namespace Stream.Graph
open Bautin.Sky (Lee off dip res)
variable {t l s:ℝ}
local notation "dip" => Bautin.Sky.dip

variable {a e b s v:ℝ}
theorem drag_bound (ha:0<a) (he:0<e) (hy:0<y):
    0<drag a e y ∧ drag a e y≤1+a/e:=by
  unfold drag;refine ⟨by positivity,?_⟩
  gcongr
  linarith
theorem turn_bound (ha:0<a) (he:0<e) (hy:0<y):0≤turn a e y ∧ turn a e y≤a/e:=by
  unfold turn;refine ⟨by positivity,?_⟩
  rw [div_le_div_iff₀ (by positivity) he]
  linarith only [mul_nonneg ha.le (show 0≤y^2+y*e+e^2 by positivity)]
theorem ends (a e:ℝ) : Tendsto (drag a e) atTop (𝓝 1) ∧ Tendsto (turn a e) atTop (𝓝 0):=by
  have hi:Tendsto (fun y:ℝ=>(y+e)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop e tendsto_id)
  constructor
  · unfold drag;simpa only [div_eq_mul_inv,mul_zero,add_zero] using (hi.const_mul a).const_add 1
  have hh:Tendsto (fun y:ℝ=>a*((y+e)⁻¹-e*((y+e)⁻¹)^2)) atTop (𝓝 0):=by
    simpa using (hi.sub ((hi.pow 2).const_mul e)).const_mul a
  refine hh.congr' ((eventually_gt_atTop (-e)).mono fun y hy=>?_)
  have he:y+e≠0:=by linarith only [hy]
  unfold turn;field_simp;ring
theorem tip_rate (u:Flight c) (he:0<e) (hy:0<y):
    HasDerivAt (tip u a e s) (rateTerm u a e s y/y) y:=by
  have hd:=(((hasDerivAt_const y a).fun_div ((hasDerivAt_id' y).add_const e) (by positivity)).const_add 1).const_mul s
  apply ((u.tangent_rate hy).fun_sub hd).congr_deriv
  unfold rateTerm turn;field_simp;ring
theorem push (u:Flight c) (h:Wide c) (he:0<e) (ha:0<a) (hv:0<v) (hs:0<s)
    (hB:v*(c.A+(w c)^2)<b) (hh:s*c.k*(1+a/e)^2≤v/2) (hy:0<y) (hg:b≤gainAt u a e y):
    rateTerm u a e s y*Flight.run (slide c (-(1+v)*s)) (tip u a e s y) y<
      res (slide c (-(1+v)*s)) (tip u a e s y) y:=by
  apply sub_pos.mp
  rw [neg_mul,pressure u h.toSun _ _ _ _ _ he hy]
  obtain ⟨hd,hd'⟩:=drag_bound ha he hy
  have hn:0≤s*drag a e y*turn a e y:=mul_nonneg (mul_pos hs hd).le (turn_bound ha he hy).1
  have ht:0≤v/2+s*drag a e y*(turn a e y-c.k*drag a e y):=by
    have h₁:= (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hd' 2) (mul_pos hs h.toSun.k_pos).le).trans hh
    linarith only [h₁,hn]
  have hi:0<v*(y-c.A)*(1+y)+gainAt u a e y-v*y^2/2:=by
    unfold w at hB
    linarith only [hg,hB,mul_nonneg hv.le (sq_nonneg (y-c.A+1)),mul_nonneg hv.le (sq_nonneg (c.A-1))]
  linarith only [mul_pos hs hi,mul_nonneg (show 0≤s*y^2 by positivity) ht]
end Stream.Graph

end Chambers.Ascend.Dune
