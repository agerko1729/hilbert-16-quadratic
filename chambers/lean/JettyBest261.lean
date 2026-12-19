import JettyCargo261
import JettyMinimum261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Jetty
open FourCycles Saddle Restoration Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
variable {p:Params} {m:Plane} {x y L I J:ℝ}
open Ascend.Basin.Peak (tail tail_le)
open Vale (Pin Core Above)
structure Best (p:Params) extends Cargo where
  equal:chart.q=p.q ∧ chart.C=p.C
  fixed:∀ n,(v n).q=p.q ∧ (v n).C=p.C
  joined:∀ n,JoinedIn U (model p) (model (v n))
  bound:∀ (q:Params) (a:Plane),q.q=p.q → q.C=p.C → LeastSide q →
    JoinedIn U (model p) (model q) → Pair q a → chart.A≤q.A
theorem best (hp:LeastSide p) (w:Pair p m):Nonempty (Best p):=by
  have ha:=negative (w.least hp)
  have hh:Ascend.base p∈slopeSet p (bottom p):=⟨le_rfl,
    (room (v:=Ascend.base p) hp.right ha le_rfl).le,JoinedIn.refl w.live,ha,m,w.sink,⟨w⟩⟩
  obtain ⟨u,hu,hmin⟩:=(compact_slopeSet p (bottom p)).exists_isMinOn ⟨Ascend.base p,subset_closure hh⟩ continuous_fst.continuousOn
  obtain ⟨v,hv,ht⟩:=mem_closure_iff_seq_limit.mp hu
  have hw:=Area.survives ha.toIndex ht (fun n=>(hv n).2.2.2.1)
  choose a hl hs using fun n=>(hv n).2.2.2.2
  let z (n:ℕ):=(hs n).some
  obtain ⟨b,φ,hφ,hb⟩:=mark_subseq ht hw.infinity (fun n=>(z n).low.zero)
  let r (n:ℕ):=fit p (v (φ n))
  have hq:Tendsto (fun n=>code (r n)) atTop (𝓝 (code (fit p u))):=
    tendsto_const_nhds.prodMk_nhds (ht.comp hφ.tendsto_atTop)
  let t:Cargo:=⟨fit p u,b,hw,r,a ∘ φ,hq,hb,fun n=>(z (φ n)).live,
    fun n=>z (φ n),fun n=>hl (φ n)⟩
  refine ⟨⟨t,⟨rfl,rfl⟩,fun _=>⟨rfl,rfl⟩,fun n=>(hv (φ n)).2.2.1,?_⟩⟩
  intro q m hq hc hp' hj h
  by_cases hl:q.A≤p.A
  swap;exact (hmin (subset_closure hh)).trans (le_of_lt (lt_of_not_ge hl))
  have he:fit p (Ascend.base q)=q:=by unfold fit Ascend.base;rw [←hq,←hc]
  have ha:Area (fit p (Ascend.base q)):=he.symm ▸ negative (h.least hp')
  have hv:Ascend.base q∈slopeSet p (bottom p):=by
    refine ⟨hl,(room hp.right ha hl).le,?_,ha,?_⟩
    · rwa [he]
    rw [he];exact ⟨m,h.sink,⟨h⟩⟩
  exact hmin (subset_closure hv)
end Chambers.Jetty