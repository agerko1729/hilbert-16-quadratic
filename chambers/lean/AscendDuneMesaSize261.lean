import AscendDuneMesaArc261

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


namespace Mesa
open Bautin.Sky (g off railA res)
open Bautin.Sky.Flight (run)
open Arch.Arc
variable {p:Params} (u:Flight p) {a b t s:ℝ}
local notation "N" => Bautin.Sky.slope
local notation "δ₀"=>Bautin.Sky.dip

theorem size (h:Range p):δ₀ p≤(5/2)*(off p)^2:=by
  have ha:=h.pos
  have hq:=h.left
  have hs:0<1+2*p.q:=h.bank
  have hx:p.A≤2*(p.A-1)^2:=by nlinarith only [h.large]
  have hy:4*(1+2*p.q)≤5*(1+p.q):=by linarith only [h.high]
  have he:=mul_le_mul hx hy (show 0≤4*(1+2*p.q) by positivity)
    (show 0≤2*(p.A-1)^2 by positivity)
  unfold Bautin.Sky.dip g off
  field_simp
  linarith only [he]
theorem product (q a r l:ℝ) (hq:0<q) (hh:q<1/3) (ha:0<a) (hr:0<r) (hl:0<l)
    (hd:a≤(5/2)*r^2) (he:l*r=q^2*a/2):
    (2*q*l*r+2*q^2*a+q*a/1000)^2 < 4*((1-2*q)*r-l-r/1000)*l*(1+2*q)*a:=by
  have h₂:q^2≤1/9:=by nlinarith only [hh,hq]
  have hn:l≤(5/36)*r:=by
    apply (mul_le_mul_iff_left₀ hr).mp
    linarith only [he,mul_le_mul h₂ hd ha.le (by norm_num)]
  have hw:0<1+2*q:=by linarith only [hq]
  have hA:8/25≤(1-2*q-5/36-1/1000)*(1+2*q):=by linarith only [hh,h₂]
  have hB:(8/25)*r≤((1-2*q)*r-l-r/1000)*(1+2*q):=by
    linarith only [mul_le_mul_of_nonneg_right hn hw.le,mul_le_mul_of_nonneg_right hA hr.le]
  have hC:16/25*(q*a)^2≤4*((1-2*q)*r-l-r/1000)*l*(1+2*q)*a:=by
    linarith only [congrArg (fun x:ℝ=>x*a) he,mul_le_mul_of_nonneg_right hB (mul_pos hl ha).le]
  have hE:2*q*l*r+2*q^2*a+q*a/1000≤79/100*(q*a):=by
    linarith only [congrArg (fun x:ℝ=>q*x) he,mul_le_mul_of_nonneg_right
      (show q^2+2*q+1/1000≤79/100 by linarith only [h₂,hh]) (mul_pos hq ha).le]
  refine (pow_le_pow_left₀ (by positivity) hE 2).trans_lt (lt_of_lt_of_le ?_ hC)
  linarith only [sq_pos_of_pos (mul_pos hq ha)]
theorem margin {a b c:ℝ} (hc:0<c) (h:b^2<4*a*c):
    ∃e>0,∀y:ℝ,0<y→ e/y≤a*y+c/y-b:=by
  have ha:0<a:=by nlinarith only [h,hc,sq_nonneg b]
  let e:=c-b^2/(4*a)
  have he:0<e:=sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by linarith only [h]))
  refine ⟨e,he,fun y hy=>?_⟩
  unfold e;field_simp
  linarith only [sq_nonneg (2*a*y-b)]

end Mesa

end Chambers.Ascend.Dune
