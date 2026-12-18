import AscendShelfSides261
import AscendShelfSign261

/-! Roots of approaching weak returns stay at positive
radius near an ordinary contact. The result retains
all restrictions on the approaching parameters. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Shelf
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
variable {x : U} {v : Site} {r : ℝ}

def frontD (z : Site × ℝ) := FourCycles.Confinement.delta (form z.1).field (vertex (form z.1)) z.2

theorem front_reg (h : LargerSide (form v)) (hc : Cross (form v) (vertex (form v)) r) :
    AnalyticAt ℝ frontD (v,r) := by
  have he := (regular_ray (smooth h.left) (vertex_good h.left) hc.ray hc.zero).1
  exact he.comp (f:=fun w : Site × ℝ => (w.2,w.1)) (x:=(v,r)) (analyticAt_snd.prod analyticAt_fst)

theorem Approach.caught (h : Approach x v) {S : Set Site} (hv : v∈closure S)
    (hG : ∀ w∈S,GoodPair x w) (h₁ : Hopf.first (model h.chart) h.src<0) (hn : ¬Pulse v) :
    ∃ r,Cross h.chart h.src r ∧ (v,r)∈closure {z : Site × ℝ | z.1∈S ∧ frontD z=0} := by
  obtain ⟨z,hz,hs⟩ := mem_closure_iff_seq_limit.mp hv
  have hg (n : ℕ) := (hG _ (hz n)).2
  have hr (n : ℕ) : ∃ r,Cross (form (z n)) (vertex (form (z n))) r := by
    obtain ⟨L,X,R,s,_⟩ := (hg n).tests
    obtain ⟨r,_,hr,_⟩ := s.repeller
    exact ⟨r,hr⟩
  choose r hr using hr
  obtain ⟨_,hB⟩ := h.box
  have hw : ¬Nonempty (Bautin.Sky.Flight h.chart) := by
    rintro ⟨u⟩
    exact hn (h.shadow u h₁)
  let a := fun n => vertex (form (z n))
  let f := fun n => model (form (z n))
  let l : Filter ℕ := WideLast.tail
  have hseq : Tendsto z l (𝓝 v) := hs.mono_left WideLast.tail_le
  have hf : Tendsto f l (𝓝 (model h.chart)) := (works h.range.left).tendsto.comp hseq
  have ha : Tendsto a l (𝓝 h.src) := (vertex_good h.range.left).continuousAt.tendsto.comp hseq
  obtain ⟨x,hx,hh⟩ := roof_limit_ray hf ha hB h.range h.strength.2.1 h.focused.zero le_rfl hw hr
  have ht := mem_closure_of_tendsto (s:={z : Site × ℝ | z.1∈S ∧ frontD z=0}) (hseq.prodMk_nhds hx)
    (Eventually.of_forall fun n => ⟨hz n,sub_eq_zero.mpr (hr n).fix⟩)
  refine ⟨x,hh.resolve_left ?_,ht⟩
  rintro ⟨rfl,_⟩
  have hi := Hopf.ordinary_negative (FlatSheet.focus_trace h.focused) h.origin_zero h₁
  obtain ⟨n,hn⟩ := (((hf.prodMk_nhds ha).prodMk_nhds hx).eventually hi).exists
  have hv := hn (hr n).ray.pos (FlatSheet.focus_trace (hg n).focus) ((evalu _ _).symm.trans (hr n).zero) (hg n).first
  simp only [Hopf.displacement,f,a,model_field,FourCycles.Confinement.delta,(hr n).fix,sub_self,lt_self_iff_false] at hv

theorem contact (h : Approach x v) (hr : Cross h.chart h.src r)
    (h₁ : Hopf.first (model h.chart) h.src<0) :
    ∀ᶠ z in 𝓝 (v,r), Focused (form z.1) → 0<frontD z → Pulse z.1 := by
  obtain ⟨L,hL,hl⟩ := negative_test h.origin_zero h.origin_trace h.origin_det h₁ hr.ray.pos
  obtain ⟨R,hR,_,hret⟩ := Last.right_window hr ⟨hL.1,hL.2.le⟩ hl.ne
  have hs := vertex_good (v:=v) h.range.left
  have he := fixed_ray h.range.left hs (hret _ ⟨le_rfl,(hL.2.trans hR).le⟩) h.focused.zero
  filter_upwards [continuousAt_snd.eventually_mem (Ioo_mem_nhds hL.2 hR),
    continuousAt_fst.eventually (he.eventually_mem (Iio_mem_nhds hl)),
    continuousAt_fst.eventually (fixed_band h.range.left hs hret h.focused.zero)] with z hz hl hs hf hp
  exact ⟨L,z.2,hf.zero,hf.range.1,hz.1,fun t ht => hs t ⟨ht.1,ht.2.trans hz.2.le⟩,hl,hp⟩

theorem fold (h : Approach x v) (hr : Cross h.chart h.src r)
    (h₁ : Hopf.first (model h.chart) h.src<0) (hn : ¬Pulse v) :
    deriv (FourCycles.Confinement.delta h.chart.field h.src) r=0 := by
  apply IsLocalMax.deriv_eq_zero
  have hs : ContinuousAt (fun t => (v,t)) r := continuousAt_const.prodMk continuousAt_id
  filter_upwards [hs.eventually (contact h hr h₁)] with t ht
  rw [show FourCycles.Confinement.delta h.chart.field h.src r=0 from sub_eq_zero.mpr hr.fix]
  exact le_of_not_gt (fun hh => hn (ht h.focused hh))

end Chambers.Ascend.Shelf