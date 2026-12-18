import SctBendRate261
import SctBendBound261
import SctBendRecover261

/-! The negative-bend simultaneous obstruction is
    removed by a compact descent on the collision
    surface. The signed-source single-cycle side
    reaches the negative-trace matched component. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Bend.Knob
variable {x y : Knob} {f : Coeff}

theorem interior.leave (h : x.interior) (he : 0<x.m.amp) (hf : Cut.adheres x.P f) :
    ∃ y : Knob,y.area ∧ y.t<x.t ∧ y.V<x.V ∧ y.m.ratio<x.m.ratio ∧ Cut.adheres y.P f := by
  have hx:=inside h
  have hv : x.m.Fit x.z:=⟨hx.factors.2.1,hx.far h.2.2.1,he,hx.weight⟩
  have h₁ : 0<x.P.d:=pos_of_mul_pos_left (hx.factors.2.1.trace_id.symm ▸ h.2.2.2) hx.trace.le
  have h₂ : Cut.full x.P:=by
    refine ⟨zero_lt_one.trans hv.2.1.a,hx.layout.1,hv.2.1.d,?_⟩
    unfold P;rw [hv.1.first]
    have ht:=hv.1.pos
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (pow_pos ht _)) (by positivity)) he
  let L:=fun s=>(x.line s).P
  have hc : ContDiffAt ℝ 1 L 0 :=
    (show ContDiffAt ℝ 1 P (x.line 0) by rw [origin];exact hx.smooth).comp 0 x.cont_line.contDiffAt
  have H : L 0=x.P := by unfold L;rw [origin]
  have ht := x.cont_line.continuous.tendsto 0
  rw [origin] at ht
  have hs : ∀ᶠ s in 𝓝 (0:ℝ), (x.line s).area := (ht.eventually h.near).mono fun _ h=>inside h
  obtain ⟨u,hu⟩:=hx.road
  have hr:=hf.continue_past (hv.robust u) h₂ h₁ H hc hu (hs.mono (fun _ hx=>hx.seam))
  obtain ⟨s,hs,hg,hu,hv⟩:=(eventually_mem_nhdsWithin.and
    ((hs.filter_mono nhdsWithin_le_nhds).and ((h.ratio_drop he).and hr))).exists
  obtain ⟨ht,hh,_⟩:=h.signs he
  exact ⟨x.line s,hg,add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hs ht),
    add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hs hh),hu,hv⟩

theorem area.arrive (h : x.area) (he : 0<x.m.amp) (hf : Cut.adheres x.P f) : Base.negativeAccess f := by
  have hx : x∈x.reaches f:=⟨⟨seats_iff.mpr ⟨h,le_rfl,le_rfl⟩,le_refl x.m.ratio⟩,hf⟩
  obtain ⟨y,⟨⟨hs,hr⟩,hf⟩,hm⟩:=compact_reaches.exists_isMinOn ⟨x,hx⟩ ct.continuousOn
  obtain ⟨hg,ht,hv⟩:=seats_iff.mp hs
  rcases hg.stop hf with h|hh
  · exact h
  obtain ⟨z,hz,ht',hv',hr',hf'⟩:=hh.leave (hg.amp h he hv hr) hf
  exact (ht'.not_ge (hm ⟨⟨seats_iff.mpr ⟨hz,ht'.le.trans ht,hv'.le.trans hv⟩,hr'.le.trans hr⟩,hf'⟩)).elim

end Chambers.Sct.Bend.Knob

namespace Chambers.Sct.Base
variable {f : Coeff}

theorem smallBend.solves (h : smallBend f) : negativeAccess f := by
  obtain ⟨m,s,h,ha,hg⟩:=h
  obtain ⟨x,hx,he,hv⟩:=(h.far ha).locate (m.edge_wall s).1 (m.edge_wall s).2
    h.slope (sub_neg.mp h.other) h.first
  exact hx.arrive he (hv.symm ▸ Cut.start h hg)

theorem frontHigh.solves (h : frontHigh f) : negativeAccess f := h.final_case.elim id smallBend.solves

theorem accessible.matched (h : accessible f) : negativeAccess f := by
  obtain ⟨P,h,hf⟩:=h
  rcases lt_or_ge P.d 0 with hd|hd
  · exact ⟨P,h.1,hd,hf⟩
  by_cases ht : P.tail 0
  · exact h.calm.lower_access h.1.pos ht hf
  exact frontHigh.solves ⟨P,h,hf,hd,ht⟩
end Chambers.Sct.Base

namespace Chambers.Sct
theorem singles_low {x : Row} (hx : x∈singles) :
    Base.negativeAccess (reflect x) ∨ Base.backLow (reflect x) := by
  rcases singles_remainder hx with h|h|h
  · exact .inl h
  · exact .inl h.solves
  exact .inr h
end Chambers.Sct