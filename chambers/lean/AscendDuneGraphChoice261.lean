import AscendDuneGraphWide261
import AscendDuneGraphValley261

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

theorem pivot (u:Flight c) (h:Wide c):
    ∃t l d,0<t ∧ t≤l ∧ l≤w c ∧ (l=t∨l=w c) ∧ 0<d ∧ d*l^2=j c ∧ 2*c.q*r u t=(1+d)*t:=by
  have ha:=h.wm
  have hp:=h.jpos
  have hq:=h.left
  have hu:0<off c:=div_pos ha (by positivity)
  let z:=w c
  let d:=j c/z^2
  have he:d*z^2=j c:=div_mul_cancel₀ _ (pow_ne_zero 2 ha.ne')
  have hz:Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hr:∀x,0<x→ContinuousAt (r u) x:=fun _ hx=>(rate u hx).continuousAt
  rcases le_total (2*c.q*r u z) ((1+d)*z) with hw|hw
  · let F:=fun x=>2*c.q*r u x-(1+d)*x
    have hc:Tendsto F (𝓝[>] (0:ℝ)) (𝓝 (2*c.q*off c)):=by
      simpa only [id_eq,mul_zero,sub_zero] using ((first u).const_mul (2*c.q)).sub (hz.const_mul (1+d))
    obtain ⟨a,ha,hh⟩:=((show ∀ᶠa in 𝓝[>] (0:ℝ),a∈Ioo 0 z from Ioo_mem_nhdsGT ha).and
      (hc.eventually (Ioi_mem_nhds (show 0<2*c.q*off c by positivity)))).exists
    have hv:ContinuousOn F (Icc a z):=fun x hx=>
      (((hr x (ha.1.trans_le hx.1)).const_mul _).sub (continuousAt_id.const_mul _)).continuousWithinAt
    obtain ⟨t,ht,hf⟩:=intermediate_value_Icc' ha.2.le hv ⟨sub_nonpos.mpr hw,hh.le⟩
    exact ⟨t,z,d,ha.1.trans_le ht.1,ht.2,le_rfl,.inr rfl,div_pos hp (sq_pos_of_pos h.wm),he,sub_eq_zero.mp hf⟩
  let F:=fun x=>2*c.q*r u x*x-x^2-j c
  have hc:Tendsto F (𝓝[>] (0:ℝ)) (𝓝 (-j c)):=by
    simpa only [id_eq,mul_zero,zero_pow two_ne_zero,sub_zero,zero_sub] using
      ((((first u).const_mul (2*c.q)).mul hz).sub (hz.pow 2)).sub_const (j c)
  obtain ⟨a,ha,hh⟩:=((show ∀ᶠa in 𝓝[>] (0:ℝ),a∈Ioo 0 z from Ioo_mem_nhdsGT ha).and
    (hc.eventually (Iio_mem_nhds (neg_neg_of_pos hp)))).exists
  have hv:ContinuousOn F (Icc a z):=fun x hx=>
    (((((hr x (ha.1.trans_le hx.1)).const_mul _).mul continuousAt_id).sub (continuousAt_id.pow 2)).sub continuousAt_const).continuousWithinAt
  have hw':0≤F z:=by unfold F;linarith only [mul_le_mul_of_nonneg_right hw (show 0≤z from h.wm.le),he]
  obtain ⟨t,ht,hf⟩:=intermediate_value_Icc ha.2.le hv ⟨hh.le,hw'⟩
  have ht':=ha.1.trans_le ht.1
  let d:=j c/t^2
  have he:d*t^2=j c:=div_mul_cancel₀ _ (pow_ne_zero _ ht'.ne')
  refine ⟨t,t,d,ht',le_rfl,ht.2,.inl rfl,by unfold d;positivity,he,?_⟩
  unfold F at hf
  exact mul_right_cancel₀ ht'.ne' (by linarith only [he,hf])
end Stream.Graph

end Chambers.Ascend.Dune
