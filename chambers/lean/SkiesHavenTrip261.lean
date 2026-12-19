import SkiesHavenBand261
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
namespace Deck
variable {T:Type*} [TopologicalSpace T] {V:T→Deck} {Z:T→Patch} {a:T}
structure Flow (V:T→Deck) (Z:T→Patch) (a:T):Prop where
  k : ContinuousAt (fun t=>(V t).K) a
  q : ContinuousAt (fun t=>(V t).q) a
  s : ContinuousAt (fun t=>(V t).s) a
  z : ContinuousAt Z a
theorem Flow.L_cont (h:Flow V Z a):ContinuousAt (fun t=>(V t).L (Basin.form (Z t))) a:=by
  have hn : 1+2*(V a).q≠0:=by linarith only [(V a).tilt]
  rcases h with ⟨hk,hq,hs,hz⟩
  simp only [L,H,J,raw,Deck.T,B,Basin.form];fun_prop (disch:=exact hn)
theorem L_cont (v:Deck):Continuous (fun z:Patch=>v.L (Basin.form z)):=
  continuous_iff_continuousAt.mpr fun a=>(show Flow (fun _:Patch=>v) id a from
    ⟨continuousAt_const,continuousAt_const,continuousAt_const,continuousAt_id⟩).L_cont
theorem Flow.pin_cont (h:Flow V Z a) (hl:(V a).L (Basin.form (Z a))≠0) (hq':0<(Z a).1.1):
    ContinuousAt (fun t=>(V t).pin (Basin.form (Z t))) a:=by
  have hn : 1+2*(V a).q≠0:=by linarith only [(V a).tilt]
  have hm : 1+2*(Z a).1.1≠0:=by linarith
  have hx:=h.L_cont
  rcases h with ⟨hk,hq,hs,hz⟩
  apply ContinuousAt.prodMk
  · apply continuousAt_pi.mpr;intro i
    fin_cases i <;> simp [rf,invert,Offset.Raw.make,j,Deck.z,left,A,D,H,J,raw,Deck.T,B,Basin.form] <;>
      fun_prop (disch:=assumption)
  simp only [rise,back,inflate,H,J,raw,Deck.T,B,vertex,Params.t,Basin.form]
  fun_prop (disch:=assumption)

theorem link_path {V:ℝ→Deck} {Z:ℝ→Patch} (hxy:x≤y) (hs:∀t∈Icc x y,Flow V Z t)
    (hh:∀t∈Icc x y,∃g,(V t).Linking (Basin.form (Z t)) g):
    (V x).Linking (Basin.form (Z x)) f↔(V y).Linking (Basin.form (Z y)) f:=by
  let W:=Icc x y
  let : PreconnectedSpace W:=Subtype.preconnectedSpace isPreconnected_Icc
  let c:=fun u:W=>(V u.1).Linking (Basin.form (Z u.1)) f
  have he:IsLocallyConstant c:=by
    apply (IsLocallyConstant.iff_eventually_eq c).mpr
    intro u
    obtain ⟨g,hg⟩:=hh _ u.2
    have hv:=(hs _ u.2).pin_cont hg.1.2.2.1.ne' hg.1.2.1.q
    filter_upwards [(continuous_subtype_val.tendsto u).eventually (hv.eventually hg.2.near)] with z hz
    have hw:=(hh _ z.2).choose_spec.1
    have hj:(V z.1).Linking (Basin.form (Z z.1)) g:=⟨hw,hz hw.zero⟩
    exact propext ⟨fun h=>hg.prepend (h.join hj),fun h=>hj.prepend (h.join hg)⟩
  exact iff_of_eq (he.apply_eq_of_preconnectedSpace ⟨x,le_rfl,hxy⟩ ⟨y,hxy,le_rfl⟩)
end Deck
end Chambers.Skies.Median.Haven