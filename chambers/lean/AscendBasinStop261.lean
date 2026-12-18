import AscendBasinContainer261

/-! A stop in a fixed angular slice leaves a closed
condition at every limiting marked coefficient sample. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles Confinement One.Stable
open Bautin (model)
open Chambers.Ascend.Basin.Peak (tail tail_le)
variable {p r : Params} {m : Plane}

def stops : Set Shove.Key :=
  {z | tr z.1.1 z.1.2=0 ∨ ∀ L R,L<z.2 → z.2<R →
    (∀ x∈Icc L R,HasRay (field z.1.1) z.1.2 x) → Confinement.delta (field z.1.1) z.1.2 R≤0}

theorem stops_present : stops.Nonempty := ⟨((0,0),0),.inl (by simp [tr])⟩

theorem stays_stopped {x : ℝ} (hz : p.field.eval m=0) (h : ((model p,m),x)∈closure stops) :
    ((model p,m),x)∈stops := by
  by_cases ht : tr (model p) m=0
  · exact .inl ht
  right
  intro L R hL hR hr
  by_contra! hh
  have h₀ : (field (model p)).eval m=0 := by rw [model_field];exact hz
  have hg : ContinuousAt (fun z : Shove.Key => (z.1,(0:ℝ))) ((model p,m),x) := by fun_prop
  have he : ContinuousAt (fun z : Shove.Key => ((z.1,R),(0:ℝ))) ((model p,m),x) := by fun_prop
  have hu : 0<Shove.gap (((model p,m),R),0) := by simpa [Shove.gap] using hh
  have hv := (Shove.valid h₀ (hr R ⟨(hL.trans hR).le,le_rfl⟩)).1.continuousAt.eventually_mem (Ioi_mem_nhds hu)
  have hc : stopsᶜ∈𝓝 ((model p,m),x) := by
    filter_upwards [hg.eventually (Shove.band h₀ hr),he.eventually hv,
      continuousAt_snd.eventually_mem (Ioo_mem_nhds hL hR),
      continuousAt_fst.eventually (Zeros.tr_continuous.continuousAt.eventually_ne ht)] with z hg hh hz ht hs
    simp only [Shove.gap,Shove.rest] at hh hg
    exact hh.not_ge ((hs.resolve_left ht) _ _ hz.1 hz.2 hg)
  obtain ⟨_,hh,h⟩ := mem_closure_iff_nhds.mp h _ hc
  exact hh h

theorem Wedge.around_stop (h : Wedge p r) (hq : 0<p.q) (hc : 0<p.C) {e : ℝ} (he : 0<e) :
    ∃ (z : Params) (a : Plane) (t : Stack z a),Wedge p z ∧ z.A≤r.A ∧
      z.field.trace a<0 ∧ Metric.infDist ((model z,a),t.c) stops<e := by
  obtain ⟨hu,ha,m,ht,⟨t⟩⟩ := h.won
  obtain ⟨w⟩ := minimize (ha.toIndex.sink ha.pos (ha.theta.trans ha.back).le t ht) t ht hu h.bottom
  obtain ⟨φ,hφ,c,ht,hc'⟩ := w.mid_tight (h.index.symm ▸ hq)
  let u := w.subseq φ hφ
  have hs : ((model u.chart,u.src),c)∈stops := by
    by_cases hz : u.chart.field.trace u.src=0
    · left;exact (trace _ _).symm.trans hz
    right
    have hd : u.chart.field.trace u.src<0 := u.tr_le.lt_of_ne hz
    let b : u.Hold := ⟨c,ht.resolve_left (fun h => hz h.2),hc'⟩
    intro L R hl hr hh
    rw [model_field] at hh ⊢
    exact b.restricted (h.floor_e hc).1 (h.floor_e hc).2
      (support_indefinite (h.force hc).le) hd hl hr hh
  have hi := Metric.infDist_zero_of_mem hs
  have hj := (u.lands.mono_left tail_le).prodMk_nhds hc'
  have hw := (Metric.continuous_infDist_pt stops).continuousAt.tendsto.comp hj
  rw [hi] at hw
  obtain ⟨n,hn⟩ := (hw.eventually (Iio_mem_nhds he)).exists
  exact ⟨_,_,u.nests n,h.within hc (u.members n),(u.members n).1,u.sink n,hn⟩

end Chambers.Ascend.Basin