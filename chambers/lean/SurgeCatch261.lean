import SurgePeg261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
open FourCycles Confinement One.Stable Ascend
variable {f:Coeff} {x:ℝ} {G:Set Plane}
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
theorem Carries.sink (c:Carries f q C r m):tr (F q C r) m<0:=by
  rw [c.area.radial c.loaded.zero c.loaded.pos]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (sub_pos.mpr (c.area.zone.trans c.beyond)) (sub_pos.mpr c.beyond))) c.loaded.pos
namespace Trip
variable (w:Trip f q C r m)
theorem shrunk (he:m=root q r) (hb:b r=0) {ε:ℝ} (hε:0<ε):
    ∀ᶠ i in (tail:Filter ℕ),Reef.Lens.Little (w.flow i) m ε:=by
  have ht:=Chambers.Hopf.zeroTrace (he.symm ▸ w.camp.area.flat hb) w.camp.room.det
  obtain ⟨δ,hδ,hh⟩:=shrinks ht (half_pos hε)
  have h:=(Chambers.Hopf.params.tendsto _).comp (w.fields.prodMk_nhds w.marks)
  filter_upwards [h.eventually hh,(w.appeal he hb).eventually (Metric.ball_mem_nhds _ hδ),
    w.marks.eventually (Metric.ball_mem_nhds _ (half_pos hε))] with i a b c
  simp only [Function.comp_apply,Flow.field_coefficients] at a
  have ha:=(w.red i).orbit
  have hm:=Loaded_good (w.haul i).loaded
  have hs:=(scene (w.haul i).area.small hm).surround ha
  have he:=a (horizon (chart q C (w.v i))) hm.1 _ ha hs ⟨_,(w.red i).peg,b⟩
  refine ⟨_,ha,fun z hz=>?_⟩
  exact lt_of_le_of_lt (dist_triangle z (w.n i) m) (by
    have h₁:dist z (w.n i)<ε/2:=he hz
    have h₂:dist (w.n i) m<ε/2:=c
    linarith only [h₁,h₂])
include w in
theorem caught (he:m=root q r) (hb:b r=0) (hg:gap q C r=0):Reef.Lens.Meets f .right:=by
  let h:=w.camp.area
  have hh:Hopf.second (F q C r) m<0:=he.symm ▸ h.downRoot hb hg
  obtain ⟨i,hi,ε,hε,hu⟩:=(h.fit w.camp.zero w.camp.top).meets h.lo h.hi h.hard w.camp.room.det
    (he.symm ▸ h.flat hb) (he.symm ▸ h.exactRoot hb hg) (by intro hn;change (0:ℝ)< -1 at hn;linarith)
  have hk:i=Reef.Kind.right:=by
    have hv:=neg_of_mul_pos_right hi hh.le
    cases i <;> first | rfl | norm_num [Reef.Kind.s] at hv
  subst i
  obtain ⟨j,hj,hl⟩:=(((w.fields.prodMk_nhds w.marks).eventually hu).and (w.shrunk he hb hε)).exists
  have ha:=w.haul j
  have hv:=hj _ rfl (ha.area.fit ha.loaded.zero ha.loaded.pos)
    (mul_pos_of_neg_of_neg ha.sink neg_one_lt_zero) ha.loaded.live hl
  exact hv.prepend ha.joined
end Trip
end Chambers.Rock.Surge