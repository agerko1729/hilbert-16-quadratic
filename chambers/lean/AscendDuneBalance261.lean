import AscendDuneGlacier261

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

namespace Balance
open FourCycles.Saddle (J Jd F heightD S)
def m₀ (c:Params) := c.k/c.q
def u (c:Params) := 3*c.k-2
def tilt (c:Params) (y:ℝ) := F c y+(m₀ c)^(u c)/(2*c.q*(J c y)^2)
def rate (c:Params) (y:ℝ) :=
    (1+y)/(y*(S c y)^2)*((c.A-m₀ c)*y^(u c)+(m₀ c-y)*(y^(u c)-m₀ c^(u c)))
theorem height (hy:0<y) : y^(u c)=(S c y)^3/y^2 := by
  rw [u,S,Real.rpow_sub hy,show 3*c.k=c.k*(3:ℕ) by ring,Real.rpow_mul_natCast hy.le]
  norm_num
theorem valid (h:Sun c) : 0<m₀ c := div_pos h.k_pos h.left
theorem velocity (h:Sun c) (hy:0<y) : HasDerivAt (tilt c) (rate c y) y := by
  have hq:=h.left
  have hs:=FourCycles.Saddle.S_pos c hy
  have hj:0<J c y:=div_pos hs (add_pos zero_lt_one hy)
  have hf:=FourCycles.Saddle.F_deriv_regular c h.k_pos.ne' hq.ne' (by positivity) hy
  have hu:=FourCycles.Saddle.J_deriv c hy
  convert! hf.add ((hasDerivAt_const y ((m₀ c)^(u c))).div ((hu.pow 2).const_mul (2*c.q))
    (show 2*c.q*(J c y)^2≠0 by positivity)) using 1
  simp only [rate,height hy,Pi.pow_apply,Jd,heightD,J,m₀]
  norm_num;field_simp;ring
theorem comparison (h:Sun c) (hy:0<y) (hh:y≠m₀ c) :
    (0<u c → (m₀ c-y)*(y^(u c)-m₀ c^(u c))<0) ∧
    (u c<0 → 0<(m₀ c-y)*(y^(u c)-m₀ c^(u c))) := by
  have hv:=valid h
  rcases hh.lt_or_gt with ht|ht
  · exact ⟨fun hk=>mul_neg_of_pos_of_neg (sub_pos.mpr ht) (sub_neg.mpr (Real.rpow_lt_rpow hy.le ht hk)),
      fun hk=>mul_pos (sub_pos.mpr ht) (sub_pos.mpr (Real.rpow_lt_rpow_of_neg hy ht hk))⟩
  exact ⟨fun hk=>mul_neg_of_neg_of_pos (sub_neg.mpr ht) (sub_pos.mpr (Real.rpow_lt_rpow hv.le ht hk)),
      fun hk=>mul_pos_of_neg_of_neg (sub_neg.mpr ht) (sub_neg.mpr (Real.rpow_lt_rpow_of_neg hv ht hk))⟩
def Stable (c:Params) (b:Bool) :=
  side b (u c) ∧ (c.A-m₀ c)*sign b≤0
theorem signed (h:Sun c) (hb:Stable c b) (hy:0<y) (hh:y≠m₀ c) : 0<(-sign b)*rate c y := by
  have hs:=FourCycles.Saddle.S_pos c hy
  have hd:0<(1+y)/(y*(S c y)^2):=by positivity
  have hv:=comparison h hy hh
  have hk:0<y^(u c):=Real.rpow_pos_of_pos hy _
  cases b
  · simp only [Stable,sign,Bool.false_eq_true,↓reduceIte,mul_one,neg_mul,one_mul,neg_pos] at hb ⊢
    exact mul_neg_of_pos_of_neg hd (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonpos_of_nonneg hb.2 hk.le) (hv.1 hb.1))
  simp only [Stable,sign,↓reduceIte,mul_neg,mul_one,neg_nonpos,neg_neg,one_mul] at hb ⊢
  exact mul_pos hd (add_pos_of_nonneg_of_pos (mul_nonneg hb.2 hk.le) (hv.2 hb.1))
end Balance
end Chambers.Ascend.Dune
