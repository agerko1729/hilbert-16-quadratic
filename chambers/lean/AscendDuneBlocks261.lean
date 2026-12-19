import AscendDuneMole261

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

namespace Breakwater
open Equal (Level)
open Bautin.Sky (res)
variable (h:Level c) (v:Flight c) {a r s t:ℝ}
open FourCycles.Saddle (S J)
variable (hw:Wall c)
include h
theorem start : Tendsto (H v) (𝓝[>] 0) (𝓝 (B c/j c)) := by
  have hq:=h.left
  have ht:0<j c:=by unfold j;positivity
  have ha:=h.pos
  have hp:=h.toSun.k_pos
  have hv:=tpos h
  let x:=c.k/c.t*v.firstValue-c.q
  have hm:M c x=v.firstValue:=by unfold M x;field_simp;ring
  have he:=press h x 0
  rw [hm,v.value_eq] at he
  have hk: c.A*(B c-j c*x)=0 := by
    simpa [E] using (mul_eq_zero.mp he.symm).resolve_left (div_pos (sq_pos_of_pos hv) hp).ne'
  have he: x=B c/j c := (eq_div_iff ht.ne').mpr (by linarith only [(mul_eq_zero.mp hk).resolve_left ha.ne'])
  rw [←he]
  exact (v.tangent_low.const_mul _).sub_const _
theorem j_top : j c≤2 := by
  apply (div_le_iff₀ (add_pos zero_lt_one h.left)).mpr
  linarith only [h.right]
theorem gradient (hy:0<y) : HasDerivAt (G c) (L c y) y := by
  have hs:=FourCycles.Saddle.S_pos c hy
  apply ((hasDerivAt_const y (W c)).fun_div (FourCycles.Saddle.S_deriv c hy) hs.ne').congr_deriv
  unfold FourCycles.Saddle.Sd L G;field_simp;ring
include hw
theorem constant (hy:0≤y) (ht:y≤1) : 0<E c (W c) y:=by
  have ha:=h.pos
  have hz:=wpos h
  have hp:=bpos h
  unfold E
  linarith only [mul_nonneg hz.le (sq_nonneg y),
    mul_nonneg hz.le hy,mul_le_mul_of_nonneg_left ht (mul_pos ha hz).le,
    mul_le_mul_of_nonneg_left (show y^2≤1 by nlinarith only [hy,ht]) (sq_nonneg (W c)),
    mul_le_mul_of_nonneg_left ht hp.le,mul_le_mul_of_nonneg_left (j_top h) (mul_pos ha hz).le,
    mul_le_mul_of_nonneg_left hw.2.2.1 ha.le,hw.2.2.2.1,mul_lt_mul_of_pos_right hw.1 hp,mul_pos ha hp]

theorem second (hy:1≤y) : L c y*(y*R c (G c y) y)≤E c (G c y) y:=by
  have hp:0<y:=zero_lt_one.trans_le hy
  have hd:0<S c y:=FourCycles.Saddle.S_pos c hp
  have hj:0<J c y:=div_pos hd (by positivity)
  have hq:=h.left
  have ha:=h.pos
  have hz : ((1+c.q)*(1+y)*G c y-B c)=(J c c.A-J c y)*(B c/J c y):=by
    unfold G W J;field_simp
  have hv:=power h (G c y) y
  rw [hz,←mul_assoc] at hv
  have hl:L c y*y= -(c.k*G c y):=div_mul_cancel₀ _ hp.ne'
  rw [←mul_assoc,hl]
  linarith only [hv,mul_nonneg (sign h hw hy) (div_pos (bpos h) hj).le]
end Breakwater
end Chambers.Ascend.Dune
