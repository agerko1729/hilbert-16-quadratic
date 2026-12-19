import AscendDunePathSlope261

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

def ratio (c:Params) (s x:ℝ):=((1+c.q)*mRate c s x-2-x)/(c.k*frame c s x)
def profile (c:Params) (s x:ℝ):=c.t^2*((1+c.q)-(1+2*c.q)*x*ratio c s x-2*c.q*ratio c s x)
namespace Initial
include h
theorem ratio_eq (hx:x∈Icc 0 s):x*ratio c s x=A c s x:=by
  have hr:=h.frame_pos hx
  have hq:=h.left
  have hk:=h.toSun.k_pos
  unfold ratio A room
  field_simp
  unfold frame
  field_simp;ring
theorem ratio_zero:ratio c s 0=(1+c.q)/c.q:=by
  have hq:=h.left
  have hk:=h.toSun.k_pos
  simp only [ratio,frame,mRate,zero_div,Real.zero_rpow hq.ne',mul_zero,zero_mul,add_zero,sub_zero]
  field_simp;unfold Params.k;ring
theorem profile_eq (hx:x∈Ioc 0 s):profile c s x=C c s x*x^2:=by
  unfold profile C cutoff
  rw [←h.ratio_eq (Ioc_subset_Icc_self hx)]
  have hp:=hx.1
  field_simp
theorem early (a:ℝ) : ∃x∈Ioo 0 s,C c s x<a:=by
  have hq:=h.left
  have hs:=h.leftPeak
  have hk:=h.toSun.k_pos
  have hh:=h.frame_pos ⟨le_rfl,hs.le⟩
  have hc:ContinuousAt (mRate c s) 0:=by
    unfold mRate
    exact (((continuousAt_id.div_const s).rpow_const (.inr hq.le)).const_mul _).const_add _
  have hr:ContinuousAt (ratio c s) 0:=by
    unfold ratio
    exact (((hc.const_mul _).sub_const _).sub continuousAt_id).div
      (((continuousAt_id.mul hc).const_add _).const_mul _) (mul_ne_zero hk.ne' hh.ne')
  have hv:ContinuousAt (fun x=>profile c s x-a*x^2) 0:=by unfold profile;fun_prop
  have ht:profile c s 0-a*0^2<0:=by
    have hh:profile c s 0= -c.t^2*(1+c.q):=by unfold profile;rw [h.ratio_zero];field_simp;ring
    rw [hh]
    have htp:0<c.t^2*(1+c.q):=by unfold Params.t;positivity
    linarith only [htp]
  obtain ⟨x,hx,he⟩:=((show ∀ᶠx in 𝓝[>] (0:ℝ),x∈Ioo 0 s from Ioo_mem_nhdsGT hs).and
    ((hv.eventually_mem (Iio_mem_nhds ht)).filter_mono nhdsWithin_le_nhds)).exists
  rw [h.profile_eq (Ioo_subset_Ioc_self hx)] at he
  exact ⟨x,hx,(mul_lt_mul_iff_left₀ (sq_pos_of_pos hx.1)).mp (sub_neg.mp he)⟩
end Initial
end Stream.Lowland

end Chambers.Ascend.Dune
