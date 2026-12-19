import AscendDuneIncline261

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

namespace Initial
include h
theorem above (hx:x∈Ioo 0 s):x<A c s x:=by
  let f:=fun v=>v-A c s v
  have hd (v) (hv:v∈Icc x s):HasDerivAt f (1-AD c s v) v:=
    (hasDerivAt_id' v).fun_sub (h.derivative ⟨hx.1.trans_le hv.1,hv.2⟩)
  have hz (v) (hv:v∈Icc x s) (hf:f v=0):0<deriv f v:=by
    rw [(hd v hv).deriv,AD,←sub_eq_zero.mp hf];simp
  by_contra! he
  have hh:=Excursion.upcross hx.2 (fun v hv=>(hd v hv).differentiableAt) hz (sub_nonneg.mpr he)
  have hh:=sub_pos.mp hh
  rw [h.firstA] at hh
  exact h.rightPeak.not_gt hh
theorem rangeA (hx:x∈Ioc 0 s) : x≤A c s x ∧ A c s x≤c.A:=by
  rcases hx.2.eq_or_lt with rfl|hs
  · rw [h.firstA];exact ⟨h.rightPeak,le_rfl⟩
  have hd (v) (hv:v∈Icc x s):=h.derivative ⟨hx.1.trans_le hv.1,hv.2⟩
  have hm:MonotoneOn (A c s) (Icc x s):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun z hz=>(hd _ hz).continuousAt.continuousWithinAt)
    · exact fun z hz=>(hd z (interior_subset hz)).differentiableAt.differentiableWithinAt
    intro z hz
    rw [(hd z (interior_subset hz)).deriv,AD]
    rw [interior_Icc] at hz
    have hp:=hx.1.trans hz.1
    have hv:=sub_pos.mpr (h.above ⟨hp,hz.2⟩)
    have hr:=h.room_pos ⟨hp.le,hz.2.le⟩
    positivity
  exact ⟨(h.above ⟨hx.1,hs⟩).le,(hm ⟨le_rfl,hs.le⟩ ⟨hs.le,le_rfl⟩ hs.le).trans_eq h.firstA⟩
theorem boundW (hx:x∈Ioc 0 s):0<c.k-c.q*A c s x:=by
  have he:=h.lower
  unfold lo at he
  linarith only [he,h.pos,mul_le_mul_of_nonneg_left (h.rangeA hx).2 h.left.le]
end Initial

def cutoff (c:Params) (a x:ℝ) := c.t^2*((1+c.q)-(1+2*c.q)*a-2*c.q*a/x)/x^2
def C (c:Params) (s x:ℝ):=cutoff c (A c s x) x
def CD (c:Params) (s x:ℝ):=c.t^2*(2*c.q*A c s x/x-(1+2*c.q+2*c.q/x)*x*AD c s x)/x^3-2*C c s x/x
theorem critical (hx:0<x) : Rock.K c x=c.C-cutoff c c.A x:=by
  rw [expand' hx.ne']
  unfold E₁ D₁ cutoff;field_simp;ring
include h
theorem Initial.firstC : C c s s=c.C:=by
  rw [C,h.firstA]
  exact (sub_eq_zero.mp ((critical h.leftPeak).symm.trans h.peak)).symm
theorem Initial.curveD (hx:x∈Ioc 0 s) : HasDerivAt (C c s) (CD c s x) x:=by
  have hp:=hx.1
  have hd:=h.derivative hx
  have hh:=hasDerivAt_id' x
  have hv:=((hd.const_mul (1+2*c.q)).const_sub (1+c.q)).fun_sub
    ((hd.const_mul (2*c.q)).fun_div hh hp.ne')
  apply ((hv.const_mul (c.t^2)).fun_div (hh.pow 2) (pow_ne_zero _ hp.ne')).congr_deriv
  simp only [CD,C,cutoff,Pi.pow_apply]
  norm_num;field_simp;ring
end Stream.Lowland

end Chambers.Ascend.Dune
