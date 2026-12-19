import QuayGuide261
import QuayAlternating261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Quay
open FourCycles Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
open Ascend.Basin.Vale (Pin echo)
variable {p:Params} {m:Plane} {x y s t l r L I J:ℝ} {a:Patch→Plane} {u v d:Patch} {f:Coeff}
open Sct.Jump (Site Node F decode D dr dr_eq Hit returns window)
open Sct.Jump.Shoal.Keel (Shelf Visits)
open Sct.Jump (B Knot)
open Sct.Jump.Wire.Flex (Panel)
variable {c:Knot v} {z:ℝ}
open Sct.Jump.Reed (lane begin analytic derivative)
open Sct.Jump (scalar)
open Sct.Jump.Reed (edge alpha value)
open FourCycles.Restoration Ascend.Motion
open ChamberSourceVariation (ray)
open Sct.Jump (g g₀ g_smooth view_eq ratio_eq cols)
open Sct.Jump (Guide Rising tune tune_zero)

namespace Strong
variable (k:Peak v a) (ha:0<(decode v).α) (hx:Critical a v x) (hy:Critical a v y)
include k hx
theorem effect {g:ℝ→Site} {b:Node} (hg:g 0=v) (hb:HasDerivAt (fun t=>(x,g t)) b 0):
    HasDerivAt (fun t=>D a (x,g t)) (col (D a) b (x,v)) 0:=
  (k.at_hit hx.1).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hb (by simp [hg])
omit k hx
theorem down_sign {q:ℝ→ℝ} (hq:q 0=0) (hr:0<deriv q 0):∀ᶠ t in 𝓝[<] (0:ℝ),q t<0:=by
  filter_upwards [eventually_mem_nhdsWithin,(eventually_nhdsWithin_sign_eq_of_deriv_pos hr hq).filter_mono nhdsWithin_le_nhds]
    with t ht hh
  rw [sub_zero,sign_neg (show t<0 from ht)] at hh;exact sign_eq_neg_one_iff.mp hh
theorem up_sign {q:ℝ→ℝ} (hq:q 0=0) (hr:deriv q 0<0):∀ᶠ t in 𝓝[<] (0:ℝ),0<q t:=by
  filter_upwards [eventually_mem_nhdsWithin,(eventually_nhdsWithin_sign_eq_of_deriv_neg hr hq).filter_mono nhdsWithin_le_nhds]
    with t ht hh
  rw [sign_pos (sub_pos.mpr ht)] at hh;exact sign_eq_one_iff.mp hh

include k hx hy
theorem low:∃ᶠ w in 𝓝 v,D a (x,w)<0 ∧ D a (y,w)<0:=
  (from_left v).frequently ((below_unit k hx).and (below_unit k hy)).frequently
theorem high:∃ᶠ w in 𝓝 v,0<D a (x,w) ∧ 0<D a (y,w):=by
  have h (z:ℝ) (hz:Critical a v z):∀ᶠ t in 𝓝[>] (0:ℝ),0<D a (z,lane v t):=by
    have he:D a (z,lane v 0)=0:=by rw [begin];exact sub_eq_zero.mpr hz.1.fix
    filter_upwards [(eventually_nhdsWithin_sign_eq_of_deriv_pos (Quay.response k hz) he).filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin] with t ht hn
    rw [sub_zero,sign_pos (show 0<t from hn)] at ht;exact sign_eq_one_iff.mp ht
  have ht:Tendsto (lane v) (𝓝[>] 0) (𝓝 v):=by
    simpa only [begin] using (analytic v 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact ht.frequently ((h x hx).and (h y hy)).frequently

include ha
theorem mixed (hxy:x<y):∃ᶠ w in 𝓝 v,0<D a (x,w) ∧ D a (y,w)<0:=by
  obtain ⟨b,hb,hb'⟩:=exists_between (order k ha hx hy hxy)
  let g:=fun t:ℝ=>v+t • (tune v b).2
  have hg:g 0=v:=by simp [g]
  have hG:HasDerivAt g (tune v b).2 0:=by
    simpa [g] using ((hasDerivAt_id' (0:ℝ)).smul_const (tune v b).2).const_add v
  have hf (z:ℝ) (hz:Critical a v z):deriv (fun t=>D a (z,g t)) 0=
      (b-Sct.Jump.score a v z)*col (D a) B (z,v):=by
    have hd:HasDerivAt (fun t=>(z,g t)) (tune v b) 0:=
      ((hasDerivAt_const 0 z).prodMk hG).congr_deriv (by rw [←tune_zero v b])
    rw [(effect k hz hg hd).deriv,gain k ha hz]
  have he (z:ℝ) (hz:Critical a v z):D a (z,g 0)=0:=by rw [hg];exact sub_eq_zero.mpr hz.1.fix
  have h₁:=up_sign (q:=fun t=>D a (x,g t)) (he x hx)
    ((hf x hx).trans_lt (mul_neg_of_neg_of_pos (sub_neg.mpr hb') (response k ha hx).1))
  have h₂:=down_sign (q:=fun t=>D a (y,g t)) (he y hy)
    ((hf y hy).trans_gt (mul_pos (sub_pos.mpr hb) (response k ha hy).1))
  have ht:Tendsto g (𝓝[<] 0) (𝓝 v):=by rw [←hg];exact hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact ht.frequently (h₁.and h₂).frequently
end Strong
end Chambers.Quay
