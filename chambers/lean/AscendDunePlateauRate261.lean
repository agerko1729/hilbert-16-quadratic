import AscendDunePlateauHead261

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


namespace Plateau
open Arch.Arc
variable {p:Params} {a b t s:ℝ}
local notation "idx" => FourCycles.One.index

def depth (p:Params) (s:ℝ):=p.β*Real.exp ((3/2:ℝ)*(Real.log (ledge p s)-Real.log (ledge p p.A))
    -(1/2:ℝ)*(Real.log (1+s)-Real.log (1+p.A)))
def chi (p:Params) (s:ℝ):=depth p s*(p.k-p.q*s)/(p.k*(1+s)^2)
def slope (p:Params) (s:ℝ):=depth p s*(ledge p s+3)/((1+s)*ledge p s)
def fall (p:Params) (s:ℝ):=depth p s*(5-(1+2*p.q)*(1+s))/(p.k*(1+s)^3*ledge p s)
def sky (p:Params) (s:ℝ):={p with C:=p.C-p.θ+chi p s}
def site (p:Params) (s:ℝ):=Arch.chart (sky p s) s (depth p s)
def point (p:Params) (s:ℝ):=param (site p s)
def scale (p:Params):=(1+p.A)/ledge p p.A
theorem depth_same (p:Params):depth p p.A=p.β:=by simp [depth]
theorem depthD (hs:0<s) (hn:0<ledge p s):HasDerivAt (depth p) (slope p s) s:=by
  have h:=hasDerivAt_id' s
  have hl:HasDerivAt (ledge p) p.k s:=by
    exact ((h.const_mul p.k).sub_const (1+p.q)).congr_deriv (mul_one _)
  have hh:=((hl.log hn.ne').sub_const (Real.log (ledge p p.A))).const_mul (3/2:ℝ)
  have hr:=(((h.const_add 1).log (add_pos zero_lt_one hs).ne').sub_const (Real.log (1+p.A))).const_mul (1/2:ℝ)
  apply (((hh.fun_sub hr).exp).const_mul p.β).congr_deriv
  unfold slope depth
  field_simp
  unfold ledge Params.k; ring
theorem chiD (hs:0<s) (hn:0<ledge p s) (hk:0<p.k):HasDerivAt (chi p) (fall p s) s:=by
  have h:=hasDerivAt_id' s
  have hb:0<p.k*(1+s)^2:=by positivity
  apply (((depthD hs hn).fun_mul ((h.const_mul p.q).const_sub p.k)).fun_div
    (((h.const_add 1).fun_pow 2).const_mul p.k) hb.ne').congr_deriv
  unfold slope fall;field_simp
  unfold ledge Params.k;ring
theorem skyD (hs:0<s) (hn:0<ledge p s) (hk:0<p.k):HasDerivAt (fun x=>(sky p x).C) (fall p s) s:=
  (chiD hs hn hk).const_add _
namespace Head
variable (h:Head p)
include h
theorem depth_pos (s:ℝ):0<depth p s:=mul_pos h.away (Real.exp_pos _)
theorem here (hs:p.A≤s):0<ledge p s:=h.step.trans_le (sub_le_sub_right
  (mul_le_mul_of_nonneg_left hs h.toSun.k_pos.le) _)
theorem height (hs:p.A≤s):5<(1+2*p.q)*(1+s):=
  h.large.trans_le (mul_le_mul_of_nonneg_left (add_le_add_right hs _) h.toSun.bank.le)
theorem negative (hs:p.A≤s):fall p s<0:=by
  have ha:=h.pos.trans_le hs
  have hk:=h.toSun.k_pos
  have hr:=h.here hs
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (h.depth_pos s) (sub_neg.mpr (h.height hs))) (by positivity)
theorem chi_same:chi p p.A=p.θ:=by
  have hk:=h.toSun.k_pos
  have ha:=h.pos
  rw [chi,depth_same,h.eqn,mul_div_cancel_left₀ _ (by positivity)]
theorem sky_same:sky p p.A=p:=by simp [sky,h.chi_same]
theorem site_same (hg:Good p):site p p.A=codeP p:=by
  rw [site,h.sky_same,depth_same,Arch.origin (hg.rest h.zero)]
theorem steady (hs:p.A≤s):ContinuousAt (site p) s:=by
  have ha:=h.pos.trans_le hs
  have hr:=h.here hs
  have hc:ContinuousAt (chi p) s:=(chiD ha hr h.toSun.k_pos).continuousAt
  have hd:ContinuousAt (depth p) s:=(depthD ha hr).continuousAt
  unfold site Arch.chart sky Params.t;dsimp;fun_prop
end Head
end Plateau

end Chambers.Ascend.Dune
