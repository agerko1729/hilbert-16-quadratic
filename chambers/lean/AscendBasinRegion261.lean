import AscendBasinReverse261
import AscendBasinSlopes261

/-! The same compactness bounds apply to every strong stack
in a fixed sink chart as long as the passive residue stays positive. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles Confinement One.Stable
open Bautin (model)
variable {p : Params} {m : Plane}
theorem Index.fit (h : Index p) (v : Base) : Index (Ascend.fit p v) :=
  ⟨h.low,h.high,h.ne,h.force,h.theta⟩
theorem Index.range (h : Index p) (ha : 0<p.A) : p.saddleRange :=
  ⟨ha,h.k_pos.ne',h.ne,h.bank.ne'⟩

theorem Index.sink (h : Index p) (ha : 0<p.A) (hb : 0≤p.β)
    (t : Stack p m) (ht : p.field.trace m<0) : SinkSide p := by
  rcases h.ne.lt_or_gt with hq|hq
  · exact .inl (t.least_bounds ⟨ha,h.low,hq,h.theta⟩)
  rcases h.force.lt_or_gt with hc|hc
  swap
  · have hd : p.indefinite := ⟨ha,hc,hq,h.right⟩
    exact .inr (.inl ⟨hd,t.strict hd h.high⟩)
  have hd : Definite.Small p := ⟨ha,hq,h.k_pos,hc,h.theta⟩
  have hα : 0<p.α := by
    rcases Params.sign_of_upper_mark (h.range ha) t.low.pos t.occupied with hv|hv|hv
    · exact hv.2
    · exact (t.strong hv.1).elim
    exact (hv.1.not_ge ht.le).elim
  obtain ⟨x,hx,hr⟩ := t.down_cross
  obtain ⟨G,hG,hP⟩ := hx.ray.orbit hx.zero hx.fix
  have hv : launch m x∈G∩markRay m := hG.symm ▸ mem_singleton _
  have hz := periodic_inside hP.periodic t.good (horiz p) hv.1
  have he := ChamberInputs.smaller_sink hd hα hb ⟨t.good,ht⟩ hx.pos hz hP hr
  obtain ⟨hu,hl⟩ := ChamberInputs.smaller_residues hd hα hb ⟨t.good,ht⟩ hx.pos hz hP hr
  exact .inr (.inr ⟨hc,he,hα,hu,hl⟩)

theorem backward (t : Stack p m) (h : model p∈U) (ht : p.field.trace m<0) :
    (-(model p),m)∈Bautin.Lane := by
  refine ⟨⟨?_,?_⟩,(neg_U _).mpr h,?_,?_⟩
  · rw [Node.neg_vel,neg_eq_zero,←field_eval,model_field];exact t.low.zero
  · rw [Affine.negate_trace,←field_trace,model_field]
    simpa using neg_pos.mpr ht
  · rw [flip_jac];exact neg_neg_of_pos (ascending _ _ t.low.pos)
  rw [←Affine.sizes_neg]
  simpa [Affine.sizes,model_field] using t.count

theorem margin_cont (h : Index p) {u : Base} (hu : 0<u.1) :
    ContinuousAt (fun v => (fit p v).α) u ∧ ContinuousAt (fun v => (fit p v).β) u ∧
      ContinuousAt (fun v => (fit p v).f (fit p v).p) u := by
  have he := (add_pos zero_lt_one hu).ne'
  have ht := h.bank.ne'
  have hk := h.k_pos.ne'
  unfold Params.α Params.β Params.f Params.p Params.R
  simp only [fit,Params.k,Params.xNull_eq,Params.t]
  refine ⟨?_,?_,?_⟩ <;> fun_prop (disch := first | assumption | positivity)

end Chambers.Ascend.Basin
