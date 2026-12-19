import QuayNarrow261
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

variable {E:Type*} [NormedAddCommGroup E] {u:E} {P:E→Prop} {H:E×ℝ→Coeff}
theorem connect (hp:P u) (hg:∀ᶠ z:E×ℝ in 𝓝 (u,0),ContinuousAt H z ∧ (P z.1→0<z.2→H z∈U)):
    ∀ᶠ t in 𝓝[>] (0:ℝ),∀ᶠ w in 𝓝 u,P w→H (w,0)∈U→JoinedIn U (H (w,0)) (H (u,t)):=by
  obtain ⟨T,hT,he⟩:=Ascend.Motion.duration hg
  filter_upwards [Ioo_mem_nhdsGT hT] with t ht
  have h₀:0∈Icc (0:ℝ) T:=⟨le_rfl,hT.le⟩
  have h₁:t∈Icc (0:ℝ) T:=Ioo_subset_Icc_self ht
  obtain ⟨hc,hg⟩:=he.self_of_nhds _ h₁
  have hC:ContinuousAt (fun w=>H (w,t)) u:=hc.comp (f:=fun w:E=>(w,t)) (x:=u) (continuousAt_id.prodMk continuousAt_const)
  filter_upwards [he,hC.eventually (Duet.Hyper.near_join (hg hp ht.1))] with w he hj hw hu
  let L(s:ℝ):=H (w,s)
  have hc:ContinuousOn L (Icc 0 T):=fun s hs=>
    ((he s hs).1.comp (f:=fun t:ℝ=>(w,t)) (x:=s) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hp:=((convex_Icc (0:ℝ) T).isPathConnected ⟨0,h₀⟩).image' hc
  have hs:L '' Icc 0 T⊆U:=by
    rintro _ ⟨s,hs,rfl⟩
    rcases hs.1.eq_or_lt with he'|he'
    · rw [←he'];exact hu
    exact (he s hs).2 hw he'
  exact ((hp.joinedIn _ (mem_image_of_mem L h₀) _ (mem_image_of_mem L h₁)).mono hs).trans hj.symm

theorem swing (hv:Initial v) (hs:Settle f v)
    (hg:∀ᶠ z:Site×ℝ in 𝓝 (v,0),Side f v z.1→0<z.2→F (line d z)∈U):
    ∀ᶠ t in 𝓝[>] (0:ℝ),Label f (line d (v,t)):=by
  have ht:=line_move v d
  have hd:∀ᶠ z:Site×ℝ in 𝓝 (v,0),ContinuousAt (F ∘ line d) z ∧
      (Side f v z.1→0<z.2→(F ∘ line d) z∈U):=by
    filter_upwards [hg,ht.reg.eventually_analyticAt,ht.start.eventually hv.near] with w hg hh hw
    exact ⟨(show ContinuousAt F (line d w) from model_cont hw.fit.toIndex).comp hh.continuousAt,hg⟩
  have hm:=connect (P:=Side f v) (.inl rfl) hd
  have hr:Tendsto (fun t=>line d (v,t)) (𝓝[>] 0) (𝓝 v):=by
    simpa only [ht.home] using (linear v d).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [hm,hr.eventually hv.near] with t ht hg
  obtain ⟨w,hw,hg'⟩:=(hs.and_eventually ht).exists
  simp only [comp_apply,(line_move w d).home] at hg'
  exact ⟨hg,hw.2.trans (hg' (.inr hw) hw.2.target_mem)⟩

theorem slide (k:Peak v a) (ha:0<(decode v).α) (h:Inner a v x) (hn:¬Follows a v x)
    (hf:(field f).cycles.encard=1) (hs:Settle f v)
    (hc:Clears v d) (hd:col (D a) (0,d) (x,v)<0):
    ∀ᶠ t in 𝓝[>] (0:ℝ),Label f (line d (v,t)):=by
  have hv:=fresh k ha h.1
  apply swing hv hs
  have ht:=k.at_hit h.1.1
  have hm:=ht.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const (0:ℝ) x).prodMk (linear v d)) (by rw [(line_move v d).home])
  have hh:=descend ht (hm.deriv.trans_lt hd)
  have hr:∀ᶠ z:ℝ×(Site×ℝ) in 𝓝 (x,(v,0)),Side f v z.2.1→0<z.2.2→D a (z.1,line d z.2)<0:=by
    have H:ContinuousAt (fun z:ℝ×(Site×ℝ)=>((z.1,z.2.1),z.2.2)) (x,(v,0)):=by fun_prop
    filter_upwards [H.eventually hh,H.fst.eventually (side h k ha hf hn hs)] with z he hl hs hp
    exact (he hp).trans_le (hl hs)
  obtain ⟨S,hS,T,hT,hr⟩:=mem_nhds_prod_iff.mp hr
  have hg:=(line_move v d).start
  filter_upwards [hT,hg.eventually (narrows k ha h.1 hS),hg.eventually hv.near,hg.eventually k.place,
    hc.safe k hf hv] with z ht he hi hk hc hl hp
  by_contra! hu
  have hj:=hk hi.toShore
  obtain ⟨y,hy⟩:=hj.danger hi.active (hc hl hp) hu
  exact (hr (show (y,z)∈S×ˢT from ⟨he hj y hy,ht⟩) hl hp).ne (sub_eq_zero.mpr hy.1.fix)
end Chambers.Quay
