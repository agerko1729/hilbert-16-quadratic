/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Local copy of ChamberAffineAct.lean from the manuscript archive.
   Only imports have been renamed. -/
/-
The transformed quadratic chart with an order-two focus and a double zero.
The action for opening a simultaneous upper loop reduces to a
strict remainder of Hermite interpolation at 0 and 1.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import StrandRefAffineSmall261
import StrandRefHermite261
open ChamberHermite
open ChamberAffineSmall (H P)
open Set Filter Topology
noncomputable section
namespace ChamberAffineAct
def G (r z : ℝ) := z*(1-z)/(z+r)
def Gz (r z : ℝ) := (r-2*r*z-z^2)/(z+r)^2
def Gr (r z : ℝ) := -G r z/(z+r)
def Pz (r z : ℝ) := 2*z*S r z/(z+r)^2
def Pr (r z : ℝ) := (3*z^2/(1-2*r)^2-P r z)/(z+r)
def Hr (r z : ℝ) := z+(1+r)*z/(z+r)-(1+2*r)*Real.log (1+z/r)
def s₀ (r : ℝ) := 3/(2*(1+r)*(1-2*r))
def c (r : ℝ) := -(Hr r 1+s₀ r)/H r 1
def gain (r C : ℝ) := 1+2*r+C*r*(1+r)
def T (r C z : ℝ) := Hr r z+C*H r z+s₀ r
def Kr (r K : ℝ) := -c r*K-2*D r*s₀ r
def GE (r C z : ℝ) := Pz r z*T r C z - G r z*(Pr r z+C*P r z+2*D r*s₀ r)

variable {r z : ℝ}

structure Range (r : ℝ) : Prop where
  pos : 0 < r
  lt : r < 1/5

theorem Range.den (i : Range r) : 0 < 1-2*r := by linarith [i.lt]

theorem terminal (h1 : 0 < H r 1) : T r (c r) 1 = 0 := by
  dsimp only [T,c]
  rw [div_mul_cancel₀ _ (ne_of_gt h1)]
  ring

theorem gain_eq (i : Range r) (h1 : 0 < H r 1) :
    gain r (c r) = (1-5*r)/(2*(1-2*r)*H r 1) := by
  have hr := i.pos
  have hd := i.den
  unfold gain c
  field_simp
  unfold H Hr s₀
  field_simp
  ring

theorem at_edge (i : Range r) (h1 : 0 < H r 1) :
    (1-2*r)*(2/(1-2*r)^2-Kr r (1/(1-2*r))) =
    (1-5*r)/((1-2*r)*r*(1+r))*(1/(2*H r 1)-1-3*r) := by
  have hr := i.pos
  have hd := i.den
  have he := gain_eq i h1
  unfold Kr D s₀
  unfold gain at he
  field_simp at he ⊢
  linear_combination he

set_option maxHeartbeats 4000000 in
theorem hermite (i : Range r) (hz : -r < z) (C : ℝ) :
    GE r C z*(z+r)^2 =
      -2*gain r C*z*(u r z-h r z)+2*S r 1*T r C 1*z^4 := by
  have hr := i.pos
  have hd := i.den
  have hs : 0 < z+r := by linarith
  dsimp only [GE, gain, Pz, S, G, T, Pr, Hr, H, P, s₀, u,h,b1,b2,a,B,D]
  generalize Real.log (1+z/r)=m
  generalize Real.log (1+1/r)=n
  field_simp
  ring

theorem dz_G (hz : -r<z) : HasDerivAt (G r) (Gz r z) z := by
  have hn : z+r ≠ 0 := by linarith
  have dz := hasDerivAt_id' z
  apply ((dz.mul (dz.const_sub 1)).div (dz.add_const r) hn).congr_deriv
  dsimp [Gz]
  ring

theorem dr_G (hz : -r<z) : HasDerivAt (fun x => G x z) (Gr r z) r := by
  have hn : z+r ≠ 0 := by linarith
  apply ((hasDerivAt_const r (z*(1-z))).div ((hasDerivAt_id' r).const_add z) hn).congr_deriv
  dsimp only [Gr,G]
  field_simp
  ring

theorem dz_P (i : Range r) (hz : -r<z) : HasDerivAt (P r) (Pz r z) z := by
  have hn : z+r ≠ 0 := by linarith
  have hm := i.den
  have dz := hasDerivAt_id' z
  apply (((dz.pow 2).mul (dz.const_add (D r))).div (dz.add_const r) hn).congr_deriv
  dsimp [D,Pz,S,a,B]
  field_simp
  ring

theorem dr_P (i : Range r) (hz : -r<z) : HasDerivAt (fun x => P x z) (Pr r z) r := by
  have hn : z+r ≠ 0 := by linarith
  have hm := i.den
  have dr := hasDerivAt_id' r
  have dd := (dr.const_mul 3).div ((dr.const_mul 2).const_sub 1) hm.ne'
  apply (((dd.add_const z).const_mul (z^2)).div (dr.const_add z) hn).congr_deriv
  dsimp [Pr, P]
  field_simp
  ring

theorem dz_H (hr : 0 < r) (hz : -r<z) : HasDerivAt (H r) (G r z) z := by
  have hzr : 0 < z+r := by linarith
  have hrz : 0 < r+z := by linarith
  have hp : 0 < 1+z/r := by linarith [(lt_div_iff₀ hr).2 (show (-1)*r < z by linarith)]
  have dz := hasDerivAt_id' z
  have lg := ((dz.div_const r).const_add 1).log hp.ne'
  apply ((((dz.pow 2).neg.div_const 2).add (dz.const_mul (1+r))).sub
    (lg.const_mul (r*(1+r)))).congr_deriv
  dsimp [G]
  field_simp
  ring

theorem dr_H (hr : 0 < r) (hz : -r<z) : HasDerivAt (fun x => H x z) (Hr r z) r := by
  have hzr : 0 < z+r := by linarith
  have hrz : 0 < r+z := by linarith
  have hp : 0 < 1+z/r := by linarith [(lt_div_iff₀ hr).2 (show (-1)*r < z by linarith)]
  have dr := hasDerivAt_id' r
  have dv := dr.const_add 1
  have lg := (((hasDerivAt_const r z).div dr hr.ne').const_add 1).log hp.ne'
  apply (((dv.mul_const z).const_add (-z^2/2)).sub ((dr.mul dv).mul lg)).congr_deriv
  dsimp [Hr]
  field_simp
  ring

theorem dz_Hr (hr : 0 < r) (hz : -r<z) : HasDerivAt (Hr r) (Gr r z) z := by
  have hzr : 0 < z+r := by linarith
  have hrz : 0 < r+z := by linarith
  have hp : 0 < 1+z/r := by linarith [(lt_div_iff₀ hr).2 (show (-1)*r < z by linarith)]
  have dz := hasDerivAt_id' z
  have lg := ((dz.div_const r).const_add 1).log hp.ne'
  apply ((dz.add ((dz.const_mul (1+r)).div (dz.add_const r) hzr.ne')).sub
    (lg.const_mul (1+2*r))).congr_deriv
  dsimp [Gr, G]
  field_simp
  ring

theorem positive_gain (i : Range r) : 0 < gain r (c r) := by
  have hd := i.den
  have ht : 0 < 1-5*r := by linarith [i.lt]
  have hs := ChamberAffineSmall.height_pos i.pos
  rw [gain_eq i hs]
  positivity

theorem inward (i : Range r) : Kr r (1/(1-2*r)) < 2/(1-2*r)^2 := by
  have hd := i.den
  have hr := i.pos
  have ht : 0 < 1-5*r := by linarith [i.lt]
  have hg : 0 < 1/(2*H r 1)-1-3*r := by linarith [ChamberAffineSmall.gain hr]
  have hf := at_edge i (ChamberAffineSmall.height_pos hr)
  have hp : 0 < (1-2*r)*(2/(1-2*r)^2-Kr r (1/(1-2*r))) := by rw [hf]; positivity
  exact sub_pos.mp (pos_of_mul_pos_right hp hd.le)

theorem negative (i : Range r) (hz : -r < z) (hz' : z < 1) (hn : z ≠ 0) :
    GE r (c r) z < -2*gain r (c r) * (z^4*(1-z)/9) / (z+r)^2 ∧
    GE r (c r) z < 0 := by
  have hg := positive_gain i
  have hd : 0 < z+r := by linarith
  have hj := ChamberHermite.strict i.pos i.lt hz hz' hn
  have hv : -2*gain r (c r) < 0 := by linarith
  have hq : GE r (c r) z < -2*gain r (c r) * (z^4*(1-z)/9) / (z+r)^2 := by
    apply (lt_div_iff₀ (sq_pos_of_pos hd)).2
    rw [hermite i hz,terminal (ChamberAffineSmall.height_pos i.pos)]
    linarith only [mul_lt_mul_of_neg_left hj hv]
  refine ⟨hq, lt_of_lt_of_le hq ?_⟩
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hv.le (by positivity))
    (sq_nonneg _)

theorem nonpos (i : Range r) (hz : -r < z) (hz' : z < 1) :
    GE r (c r) z ≤ 0 := by
  by_cases hn : z = 0
  · simp [GE,Pz,G,hn]
  · exact (negative i hz hz' hn).2.le

end ChamberAffineAct
