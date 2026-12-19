import QuayPressure261

/-! A contact on the inner side of a one-cycle label
    can be lowered. At an upward merger either transverse
    sign works, even without a nondegenerate cubic jet. -/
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
open Sct.Jump.Shoal.Keel (line line_move linear speed rising descend)

theorem Merger.advance (k:Peak v a) (ha:0<(decode v).α) (h:Inner a v x) (hg:Follows a v x)
    (hf:(field f).cycles.encard=1) (hs:Settle f v) (hd:col (D a) (0,d) (x,v)≠0):
    ∀ᶠ t in 𝓝[>] (0:ℝ),Label f (line d (v,t)):=by
  obtain ⟨M,hm⟩:=protected_side k ha h hg hd
  obtain ⟨S,hS,T,hT,hh⟩:=mem_nhds_prod_iff.mp hm
  obtain ⟨l,r,hx,hsub,hj⟩:=common k ha h hg hS hf hs
  obtain ⟨P,hP,Q,hQ,hi⟩:=mem_nhds_prod_iff.mp hj
  have hL:=isOpen_Ioo.mem_nhds hx
  have hv:=fresh k ha h.1
  have ht:Tendsto (fun t=>line d (v,t)) (𝓝[>] 0) (𝓝 v):=by
    simpa only [(line_move v d).home] using (linear v d).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [eventually_mem_nhdsWithin,nhdsWithin_le_nhds hT,ht.eventually hv.near,ht.eventually k.place,
    ht.eventually hQ,ht.eventually (hits k ha h hg (inter_mem hP hL)),ht.eventually (narrows k ha h.1 hL),
    ht.eventually (corridor k ha (hg.clear k h.1.1))] with t hpos hT hv hk hQ hs hn hc
  let w:=line d (v,t)
  have hw:=hk hv.toShore
  have hu:∀s∈Ioo l r,AnalyticAt ℝ (D a) (s,w) ∧ 0<pressure a M (s,w):=
    fun s hs=>hh (show (s,t)∈S×ˢT from ⟨hsub hs,hT⟩) hpos
  have he:F w∈U:=by
    by_contra! he
    obtain ⟨y,hy⟩:=hw.danger hv.active hc he
    exact (controlled hu (hn hw _ hy) hy.1).2.ne' hy.2
  obtain ⟨s,⟨hp,hs⟩,h₁⟩:=hs hw
  exact ⟨hv,hi (show (s,w)∈P×ˢQ from ⟨hp,hQ⟩) (controlled hu hs h₁).1 he⟩

theorem opening (k:Peak v a) (ha:0<(decode v).α) (h:Inner a v x)
    (hf:(field f).cycles.encard=1) (hs:Settle f v)
    (hc:Clears v d) (hd:col (D a) (0,d) (x,v)<0):
    ∀ᶠ t in 𝓝[>] (0:ℝ),Label f (line d (v,t)):=by
  by_cases hj:Follows a v x
  · exact Merger.advance k ha h hj hf hs hd.ne
  exact slide k ha h hj hf hs hc hd
end Chambers.Quay
