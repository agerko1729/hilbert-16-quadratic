import SkiesHavenDraw261
import SkiesHavenIdeal261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open Coast
variable {w:Trine.Data}
theorem Deck.Installed.projection (h:v.Installed p w) (hy:Vale.Core p (vertex p) y):Possible (-1) w:=by
  have hk:=weak_zero h.h h.weak
  have hv:=rt_smooth w 0
  have hx:=near_turn hv (hk.symm ▸ h.h) (hk.symm ▸ h.coast.ht)
  have hz:rate w=0:=by rw [rate,←h.h.tq,h.weak,mul_zero]
  have hp:=((hv.ct (hk.symm ▸ h.h)).fst).tendsto
  change Tendsto (fun t=>(atRate w t).f) (𝓝 (0:ℝ)) (𝓝 (atRate w 0).f) at hp
  rw [hk] at hp
  obtain ⟨t,ht,ha,hF⟩:=((show ∀ᶠ t in 𝓝[<] (0:ℝ),t<0 from self_mem_nhdsWithin).and
    ((hx.and (hp.eventually (h.draw hy))).filter_mono nhdsWithin_le_nhds)).exists
  have hr:=at_roots h.h t
  have hd:Gust.Off (-1) (atRate w t):=by
    constructor
    · rw [rt];simpa using ht
    rw [Gust.at_m,hz,sub_zero];exact mul_pos_of_neg_of_neg neg_one_lt_zero (add_neg h.m ht)
  obtain ⟨G,hG⟩:=hF hr.zn.2.1 (hd.signed hr)
  exact Gust.acquires h.h h.south ⟨hd,G,hG,wraps hr ha _ hG,hr.zn.2.1⟩
theorem Deck.Active.projection (h:v.Active p) (hy:Vale.Core p (vertex p) y):∃f,v.Linking p f:=by
  obtain ⟨w,hw⟩:=h.install
  obtain ⟨g,hg⟩:=(hw.projection hy).hold
  exact ⟨g,hw.link.mpr hg⟩

theorem breach_core (hz:p.field.eval (vertex p)=0) (hp:0<p.A) (h:Vale.Breach p (vertex p)):∃y,Vale.Core p (vertex p) y:=by
  obtain ⟨a,b,c,hw,hb⟩:=h
  have hr(t)(ht:t∈Icc a b):=hw.span t ⟨ht.1,ht.2.trans hw.between.2.le⟩
  have hc:ContinuousOn (δ p.field (vertex p)) (Icc a b):=
    fun t ht=>(((hr t ht).regular hz).1.sub analyticAt_id).continuousAt.continuousWithinAt
  obtain ⟨r,hu,he⟩:=intermediate_value_Icc' hw.between.1.le hc ⟨hb.le,hw.low.le⟩
  have hv:Cross p (vertex p) r:=⟨hz,hp,hr _ hu,sub_eq_zero.mp he⟩
  refine ⟨b,hv.ray.pos.trans_le hu.2,fun t ht=>?_,hb⟩
  rcases le_total t r with hl|hl
  · exact FourCycles.Confinement.disk_return hv.periodic hv.surrounds hz
      (FourCycles.Confinement.horiz p) hv.ray.pos hv.launch_mem t ⟨ht.1,hl⟩
  exact hr t ⟨hu.1.trans hl,ht.2⟩
end Chambers.Skies.Median.Haven