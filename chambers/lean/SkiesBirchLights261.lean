import SkiesBirchBlaze261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Birch
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)

open Vale (Next)
open Bautin.Sky (Flight Rim)
open Bautin.Sky.Press (Gains)
variable {F:ℝ→Patch} {T:ℝ}
def Swept (F:ℝ→Patch) (s:ℝ):=∃d,Gains (form (F s)) d∧∀ᶠt in 𝓝[<] (0:ℝ),Next d (F (s+t)) (F s) t
theorem lights (hT:0≤T) (hc:Continuous F) (h₀:Ember (form (F 0)))
    (h:∀t∈Icc 0 T,Blaze v (form (F t)) ∧ Swept F t):∀t∈Icc 0 T,Ember (form (F t)):=by
  let S:=Icc 0 T
  let K:Set S:={t|¬Ember (form (F t))}
  have ha:IsClosed K:=by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have hg:Ember (form (F t)):=not_not.mp ht
    have hu:∀ᶠ u in 𝓝 (F t),Blaze v (form u)→Ember (form u):=(h _ t.2).1.near hg
    filter_upwards [(hc.comp continuous_subtype_val).continuousAt.eventually hu] with w hw
    exact not_not.mpr (hw (h _ w.2).1)
  intro t ht
  by_contra hn
  have hK:K.Nonempty:=⟨⟨t,ht⟩,hn⟩
  obtain ⟨u,hu,hmin⟩:=ha.isCompact.exists_isMinOn hK continuous_subtype_val.continuousOn
  let s:ℝ:=u
  have hs:0<s:=u.2.1.lt_of_ne (by intro he;exact hu (he ▸ h₀))
  have hg:∀ᶠt in 𝓝[<] (0:ℝ),Blaze v (form (F (s+t))) ∧ Ember (form (F (s+t))):=by
    filter_upwards [Ioo_mem_nhdsLT (neg_neg_of_pos hs)] with t ht
    have hv:s+t<s:=by linarith only [ht.2]
    have he:s+t∈S:=⟨by linarith only [ht.1],hv.le.trans u.2.2⟩
    refine ⟨(h _ he).1,?_⟩
    by_contra ho
    exact hv.not_ge (hmin (show (⟨s+t,he⟩:S)∈K from ho))
  have hb:Blaze v (form (F s)):=(h s u.2).1
  by_cases he:Nonempty (Flight (form (F s)))
  · obtain ⟨r⟩:=he
    obtain ⟨d,hd,hs⟩:=(h s u.2).2
    obtain ⟨t,hh,hv,hy⟩:=(hg.and (hs.and (Bautin.Sky.Press.Birch.inward r hb.cool hb.cool.down hd))).exists
    exact hh.2.no_rim (hy _ hh.1.cool (congrArg Prod.fst hv.1) (congrArg Prod.snd hv.1) hv.2.1 hv.2.2.1 hv.2.2.2)
  have hk:Tendsto (fun t:ℝ=>F (s+t)) (𝓝[<] (0:ℝ)) (𝓝 (F s)):=by
    simpa only [add_zero] using ((show Continuous (fun t:ℝ=>F (s+t)) by fun_prop).tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t,ht,hh⟩:=(hg.and (hk.eventually (hb.ends hu he))).exists
  exact hh ht.1 ht.2
end Chambers.Skies.Median.Haven.Birch