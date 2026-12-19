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

variable {d l n:ℝ}
def ratio (d n y:ℝ):=n/((d+y)*(n+y))
def pulse (d n l y:ℝ):=ratio d n y*(y+l)
def rate (d n l y:ℝ):=ratio d n y*y-pulse d n l y*(y/(d+y)+y/(n+y))
def test (p:Params) (y:ℝ):=(y-p.A)*(1+y)-bonus p y
def drag (y:ℝ):=Bautin.Sky.Pull.Rm p (u.tangent y) y-u.ratioTerm y*y^2
def pressure (d n l y:ℝ):=test p y-pulse d n l y*drag u y+rate d n l y*Q u y
theorem pulse_D (hd:0<d) (hn:0<n) (hy:0<y):HasDerivAt (pulse d n l) (rate d n l y/y) y:=by
  have ht:=hasDerivAt_id' y
  have hv:(d+y)*(n+y)≠0:=by positivity
  apply ((((hasDerivAt_const y n).fun_div ((ht.const_add d).fun_mul (ht.const_add n)) hv).fun_mul
    (ht.add_const l))).congr_deriv
  unfold rate pulse ratio;field_simp;ring
theorem size_cut (hd:0<d) (hn:1≤n) (hl:0<l):∃B,∀y,0<y→ |(1+y)*pulse d n l y|≤B ∧ |(1+y)*rate d n l y|≤B:=by
  have hN:=zero_lt_one.trans_le hn
  let K:=n*(1+l/d)
  have hK:0<K:=by unfold K;positivity
  refine ⟨2*K,fun y hy=>?_⟩
  have hh:0<1+y:=by linarith only [hy]
  have hR:0<ratio d n y:=by unfold ratio;positivity
  have hP:0<pulse d n l y:=mul_pos hR (add_pos hy hl)
  have he:(1+y)*pulse d n l y≤K:=by
    rw [show (1+y)*pulse d n l y=n*((1+y)/(n+y))*((y+l)/(d+y)) by unfold pulse ratio;field_simp]
    have hb:(1+y)/(n+y)≤1:=(div_le_one (by positivity)).mpr (by linarith only [hn])
    have hc:(y+l)/(d+y)≤1+l/d:=(div_le_iff₀ (by positivity)).mpr (by
      linarith only [div_mul_cancel₀ l hd.ne',mul_pos (div_pos hl hd) hy,hd])
    exact mul_le_mul (mul_le_of_le_one_right hN.le hb) hc (by positivity) hN.le
  have hf:0≤y/(d+y)+y/(n+y)∧ y/(d+y)+y/(n+y)≤2:=by
    refine ⟨by positivity,?_⟩
    linarith only [show y/(d+y)≤1 from (div_le_one (by positivity)).mpr (le_add_of_nonneg_left hd.le),
      show y/(n+y)≤1 from (div_le_one (by positivity)).mpr (le_add_of_nonneg_left hN.le)]
  rw [abs_of_pos (mul_pos hh hP),abs_le]
  have hj:ratio d n y*y≤pulse d n l y:=mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hl.le) hR.le
  unfold rate
  constructor
  ·linarith only [he,hK]
  constructor
  ·linarith only [he,mul_nonneg (mul_pos hh hR).le hy.le,mul_le_mul_of_nonneg_left hf.2 (mul_pos hh hP).le]
  linarith only [he,hK,mul_nonneg (mul_pos hh hP).le hf.1,mul_le_mul_of_nonneg_left hj hh.le]

end Mesa

end Chambers.Ascend.Dune
