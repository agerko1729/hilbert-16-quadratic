import QuayGood261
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

namespace Merger
variable (k:Peak v a) (ha:0<(decode v).α) (h:Inner a v x) (hf:Follows a v x)
include k ha h hf
theorem common {S:Set ℝ} (hS:S∈𝓝 x) (ho:(field f).cycles.encard=1) (hs:Settle f v):
    ∃l r,x∈Ioo l r ∧ Ioo l r⊆S ∧
      ∀ᶠ z:Node in 𝓝 (x,v),Good a l r z→F z.2∈U→JoinedIn U f (F z.2):=by
  obtain ⟨g,_⟩:=Strong.guide k ha h.1 (flat k ha h hf)
  have hh:=Strong.rise k g h.1
  obtain ⟨A,hA,T,hT,H⟩:=mem_nhds_prod_iff.mp hh
  have he:∀ᶠ w:Node in 𝓝 (x,v),AnalyticAt ℝ (D a) w ∧ returns a w.2 w.1:=
    (k.at_hit h.1.1).eventually_analyticAt.and (k.at_ray h.1.1.ray).2
  obtain ⟨Z,hZ,W,hW,L⟩:=mem_nhds_prod_iff.mp he
  obtain ⟨l,r,hx,hU⟩:=mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem hS (inter_mem hA (inter_mem hZ (sides k ha h hf))))
  have hw:Good a l r (x,v):=⟨hx,sub_eq_zero.mpr h.1.1.fix,h.1.2.ge,
    fun _ hh=>⟨fun he=>((hU hh).2.2.2.1 he).le,fun he=>((hU hh).2.2.2.2 he).le⟩⟩
  have hq:=fresh k ha h.1
  have hg:Tendsto g.aim (𝓝 ((x,v),0)) (𝓝 v):=by simpa only [g.aim_zero] using g.analytic.continuousAt.tendsto
  have hl:∀ᶠ z:Node×ℝ in 𝓝 ((x,v),0),ContinuousAt (F ∘ g.aim) z ∧
      (Good a l r z.1 → 0<z.2→F (g.aim z)∈U):=by
    filter_upwards [hT,(continuousAt_fst.snd).eventually hW,hg.eventually hW,g.analytic.eventually_analyticAt,
      hg.eventually hq.near,hg.eventually k.place,hg.eventually (narrows k ha h.1 (isOpen_Ioo.mem_nhds hx)),
      hg.eventually (corridor k ha (hf.clear k h.1.1)),g.hold h.1] with z hT hu hW hj hq hp hn hc hh
    have hh₁:=hp hq.toShore
    refine ⟨hh₁.works.comp hj.continuousAt,fun h' ht=>?_⟩
    by_contra! hbad
    obtain ⟨y,hy⟩:=hh₁.danger hq.active hc hbad
    refine protects (x:=z.1.1) (v:=z.1.2) h' hh ?_ (hn hh₁ _ hy) hy
    intro s hs
    have hZ: s∈Z:=(hU hs).2.2.1
    exact ⟨(L (show (s,z.1.2)∈Z×ˢW from ⟨hZ,hu⟩)).1,
      (L (show (s,g.aim z)∈Z×ˢW from ⟨hZ,hW⟩)).1,H (show (s,z)∈A×ˢT from ⟨(hU hs).2.1,hT⟩) ht⟩
  obtain ⟨t,ht⟩:=(connect (H:=F ∘ g.aim) hw hl).exists
  have he:∀ᶠ z:Node in 𝓝 (x,v),Good a l r z→F z.2∈U→JoinedIn U (F z.2) (F (g.aim ((x,v),t))):=by
    filter_upwards [ht,g.starts] with z hz he
    simpa only [comp_apply,Sct.Jump.Guide.aim,he] using hz
  obtain ⟨w,⟨hw,hs'⟩,hh,hy,hu⟩:=((solo k ha h hf ho hs).and_eventually
    (he.and ((continuousAt_fst.eventually (isOpen_Ioo.mem_nhds hx)).and (continuousAt_snd.eventually hW)))).exists
  have hG:Good a l r w:=good hs' hy (fun y hy=>(L (show (y,w.2)∈ Z×ˢW from ⟨(hU hy).2.2.1,hu⟩)).2)
  have hj:=hw.2.trans (hh hG hw.2.target_mem)
  exact ⟨l,r,hx,fun _ h=>(hU h).1,he.mono fun _ h hz hu=>hj.trans (h hz hu).symm⟩
end Merger
end Chambers.Quay
