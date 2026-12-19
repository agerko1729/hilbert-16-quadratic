import SkiesHavenProjection261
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
open Peak (tail)
abbrev Tube:=(ℝ×Patch)×ℝ
def stop (g:Squall v f p):Tube:=((g.r,code p),0)
def Present (v:Deck) (f:Coeff) (z:ℝ×Patch):=v.Linking (form z.2) f ∧ Down (form z.2) z.1
def Lands (v:Deck) (f:Coeff) (z:Patch):=z∈closure {u:Patch|v.Linking (form u) f}
variable {F:Tube→Patch} {V:ℝ→Deck} (g:Squall v f p)
theorem Squall.sail (ha:AnalyticAt ℝ F (stop g)) (hF:∀u,F (u,0)=u.2)
    (he:V 0=v) (hc:∀t,Deck.Flow V (fun _=>code p) t)
    (hu:∀ᶠ z in 𝓝 (stop g),Present v f z.1→0<z.2→∃a,(V z.2).Linking (form (F z)) a):
    ∀ᶠ t in 𝓝[>] (0:ℝ),Lands (V t) f (F ((g.r,code p),t)):=by
  obtain ⟨T,hT,H⟩:=Motion.duration (ha.eventually_analyticAt.and hu)
  let b:=fun n=>(g.x n,code (g.z n))
  have hb:Tendsto b tail (𝓝 (g.r,code p)):=g.roots.prodMk_nhds g.params
  have hj(n):Present v f (b n):=⟨g.joins n,g.down n⟩
  filter_upwards [Ioo_mem_nhdsGT hT] with s hs
  have ht:=(H.self_of_nhds s (Ioo_subset_Icc_self hs)).1.continuousAt
  apply mem_closure_of_tendsto (ht.tendsto.comp (hb.prodMk_nhds (tendsto_const_nhds (x:=s))))
  filter_upwards [hb.eventually H] with i hi
  let Z:=fun t=>F (b i,t)
  have h₀:(V 0).Linking (form (Z 0)) f:=by unfold Z;rw [he,hF];exact (hj i).1
  have hg(t)(ht:t∈Icc 0 s):Deck.Flow V Z t:=by
    have hk:=(hi t ⟨ht.1,ht.2.trans hs.2.le⟩).1.continuousAt
    exact ⟨(hc t).k,(hc t).q,(hc t).s,hk.comp (continuousAt_const.prodMk continuousAt_id)⟩
  have hv(t)(ht:t∈Icc 0 s):∃a,(V t).Linking (form (Z t)) a:=by
    rcases ht.1.eq_or_lt with e|e
    · subst t;exact ⟨f,h₀⟩
    exact (hi t ⟨ht.1,ht.2.trans hs.2.le⟩).2 (hj i) e
  exact (Deck.link_path hs.1.le hg hv).mp h₀
theorem Ideal.floor (h:Ideal v f p) {z:Patch} (hz:Lands v f z):p.A≤z.2.1:=
  closure_minimal (t:={z:Patch|p.A≤z.2.1}) (fun x hw=>h.lower (form x) hw)
    (isClosed_le continuous_const (by fun_prop)) hz
theorem Lands.nonneg {z:Patch} (hz:Lands v f z) (hn:¬Coast.Gust.Basis (-1) f)
    (hi:Index (form z)):0≤grade (form z):=by
  by_contra! hh
  obtain ⟨u,hu,hg⟩:=mem_closure_iff_nhds.mp hz _ ((Vale.grade_cont hi).eventually_lt_const hh)
  exact hu.not_ge ((hg.sector hn).2.1.le)
end Chambers.Skies.Median.Haven