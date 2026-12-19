import AscendDuneHollow261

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

namespace Stream.Lowland
variable {t s l:ℝ}
variable (h:Initial c s)

def weight (c:Params) (s:ℝ):=((1+s)^2/hi c-1/(1+c.q))/s
def mRate (c:Params) (s x:ℝ):=1/c.q+(weight c s-1/c.q)*(x/s)^c.q
def frame (c:Params) (s x:ℝ):=1/(1+c.q)+x*mRate c s x
def room (c:Params) (s x:ℝ):=(1+x)^2/frame c s x
def A (c:Params) (s x:ℝ):=(1+c.q-room c s x)/c.k
def AD (c:Params) (s x:ℝ):=(A c s x-x)*room c s x/(x*(1+x))
namespace Initial
include h
theorem hroom:0<hi c :=by
  have he:=small h.toSun h.lower
  unfold hi Params.k;linarith only [he,h.left,mul_pos h.pos h.left]
theorem weight_pos : 0<weight c s:=by
  have hh:=h.hroom
  have hq:=h.left
  have hs:=h.leftPeak
  unfold weight
  apply div_pos _ hs
  rw [sub_pos,div_lt_div_iff₀ (by positivity) hh]
  unfold hi
  linarith only [mul_pos h.toSun.k_pos h.pos,show 0<(1+c.q)*(2*s+s^2) by positivity]
theorem frame_pos (hx:x∈Icc 0 s) : 0<frame c s x:=by
  have hh:=h.weight_pos
  have hq:=h.left
  have hs:=h.leftPeak
  have hi:0≤(x/s)^c.q:=Real.rpow_nonneg (div_nonneg hx.1 hs.le) _
  have he:0≤1-(x/s)^c.q:=sub_nonneg.mpr (Real.rpow_le_one (div_nonneg hx.1 hs.le)
    ((div_le_one hs).mpr hx.2) hq.le)
  have hm:0≤mRate c s x:=by
    unfold mRate
    linarith only [mul_nonneg hh.le hi,mul_nonneg (one_div_pos.mpr hq).le he]
  unfold frame;exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hx.1 hm)
theorem room_pos (hx:x∈Icc 0 s):0<room c s x:=div_pos (sq_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one hx.1)) (h.frame_pos hx)
theorem room_eq (x:ℝ):room c s x=1+c.q-c.k*A c s x:=by
  unfold A;rw [mul_div_cancel₀ _ h.toSun.k_pos.ne'];ring
theorem room0:room c s s=hi c:=by
  have hs:=h.leftPeak
  have hh:=h.hroom
  have hq:=h.left
  unfold room
  rw [div_eq_iff (h.frame_pos ⟨hs.le,le_rfl⟩).ne']
  unfold frame mRate weight
  rw [div_self hs.ne',Real.one_rpow]
  field_simp;ring
theorem firstA:A c s s=c.A:=by
  have he:=(h.room_eq s).symm.trans h.room0
  unfold hi at he
  exact mul_left_cancel₀ h.toSun.k_pos.ne' (by linarith only [he])
theorem mD (hx:0<x):HasDerivAt (mRate c s) ((c.q*mRate c s x-1)/x) x:=by
  have hs:=h.leftPeak
  have hq:=h.left
  have hd:HasDerivAt (fun t:ℝ=>t/s) (1/s) x:=(hasDerivAt_id' x).div_const s
  have hu:=(Real.hasDerivAt_rpow_const (p:=c.q) (.inl (div_pos hx hs).ne')).comp x hd
  apply ((hu.const_mul (weight c s-1/c.q)).const_add (1/c.q)).congr_deriv
  unfold mRate
  rw [Real.rpow_sub_one (div_pos hx hs).ne']
  field_simp;ring
theorem derivative (hx:x∈Ioc 0 s) : HasDerivAt (A c s) (AD c s x) x:=by
  have hp:=hx.1
  have hf:=h.frame_pos (Ioc_subset_Icc_self hx)
  have hq:=h.left
  have hk:=h.toSun.k_pos
  have hb:=hasDerivAt_id' x
  have he:HasDerivAt (frame c s) ((1+c.q)*mRate c s x-1) x:=by
    apply ((hb.fun_mul (h.mD hp)).const_add (1/(1+c.q))).congr_deriv
    field_simp;ring
  have hv:=(((hb.const_add 1).pow 2).fun_div he hf.ne').const_sub (1+c.q)
  apply (hv.div_const c.k).congr_deriv
  simp only [AD,A,room,Pi.pow_apply]
  norm_num
  field_simp
  unfold frame Params.k
  field_simp;ring
end Initial
end Stream.Lowland

end Chambers.Ascend.Dune
