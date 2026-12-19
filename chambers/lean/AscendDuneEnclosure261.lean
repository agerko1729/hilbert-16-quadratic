import AscendDuneBlocks261
import AscendDuneTransfer261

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
open FourCycles.Saddle (S)
variable (hw:Wall c)
include h hw
theorem one : W c<H v 1:=by
  have hq:=h.left
  have hj:0<j c:=by unfold j;positivity
  have hz:=wpos h
  have hh:W c<B c/j c:=by
    apply (lt_div_iff₀ hj).mpr
    linarith only [mul_le_mul_of_nonneg_left (j_top h) hz.le,hw.2.2.1,hz]
  obtain ⟨t,ht,h₀⟩:=((show ∀ᶠt in 𝓝[>] (0:ℝ),t∈Ioo 0 1 from Ioo_mem_nhdsGT zero_lt_one).and
    ((start h v).eventually (lt_mem_nhds hh))).exists
  exact transfer h v (W:=fun _=>W c) (K:=fun _=>0) ht.1 ht.2.le h₀ (fun _ _=>continuousAt_const)
    (fun t _=>hasDerivAt_const t (W c)) (fun _ hh=>by
      rw [zero_mul];exact (constant h hw (ht.1.le.trans hh.1) hh.2).le)
theorem high (hy:1≤y) : G c y<H v y:=by
  apply transfer h v (K:=L c) zero_lt_one hy (by simpa [G,S] using one h v hw)
  · intro t ht
    have hp:=zero_lt_one.trans_le ht.1
    have hu:ContinuousAt (G c) t:=(gradient h hp).continuousAt
    unfold L;fun_prop (disch:=positivity)
  · exact fun t ht=>gradient h (zero_lt_one.trans_le ht.1)
  exact fun t ht=>second h hw ht.1
theorem builds (a:ℝ) : ∀ᶠy in atTop,a<y*H v y:=by
  have hp:=wpos h
  filter_upwards [eventually_gt_atTop (1:ℝ),(tendsto_rpow_atTop h.left).eventually
    (eventually_gt_atTop (a/W c))] with y hy hh
  have hz:=zero_lt_one.trans hy
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (high h v hw hy.le).le hz.le)
  rw [G,S,show y*(W c/y^c.k)=y^c.q*W c by
    rw [show c.q=1-c.k by unfold Params.k;ring,Real.rpow_sub hz,Real.rpow_one];ring]
  exact (div_lt_iff₀ hp).mp hh
theorem growth : ∀ᶠ y in atTop,0<H v y ∧ 0<deriv (H v) y:=by
  filter_upwards [eventually_gt_atTop (1:ℝ),builds h v hw (4*(c.A+B c)),
    (finish h v).eventually (gt_mem_nhds (by norm_num: (0:ℝ)<1/2))] with y hy hz ht
  have hy':=zero_lt_one.trans hy
  have hb:=bpos h
  have ha:=h.pos
  have hp:0<H v y:=pos_of_mul_pos_right ((show 0<4*(c.A+B c) by positivity).trans hz) hy'.le
  refine ⟨hp,?_⟩
  rw [(speed h v hy').deriv]
  apply div_pos _ (pos h v hy')
  unfold E
  linarith only [mul_lt_mul_of_pos_right ht (mul_pos hp (sq_pos_of_pos hy')),
    mul_lt_mul_of_pos_right hz hy',mul_lt_mul_of_pos_right ht (mul_pos ha hy'),
    mul_le_mul_of_nonneg_left (j_top h) (mul_pos ha hp).le,
    mul_pos ha hb,mul_pos hp hy',mul_pos hb hy',mul_lt_mul_of_pos_left hy ha,mul_lt_mul_of_pos_left ht ha]
theorem excludes (v:Flight c) : False:=by
  obtain ⟨r,hr⟩:=eventually_atTop.mp (growth h v hw)
  have hm:StrictMonoOn (H v) (Ici r):=strictMonoOn_of_deriv_pos (convex_Ici r)
    (fun x hx=>(differentiableAt_of_deriv_ne_zero (hr x hx).2.ne').continuousAt.continuousWithinAt)
    (fun x hx=>(hr x (interior_subset hx)).2)
  obtain ⟨s,hs,hv⟩:=((eventually_gt_atTop r).and ((finish h v).eventually
    (gt_mem_nhds (hr r le_rfl).1))).exists
  exact hv.not_gt (hm (mem_Ici.mpr le_rfl) hs.le hs)
end Breakwater
end Chambers.Ascend.Dune
