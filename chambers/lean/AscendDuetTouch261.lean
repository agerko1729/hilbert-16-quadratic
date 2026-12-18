import AscendDuetFocal261

/-! The strict exterior sign survives when the homogeneous data
    also vary. On the opposite side there is either an orbit or
    a mixed saddle graph. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles (Params)
open Bautin (model)
open Bautin.Sky (Flight)
open Shelf (Site)
open WideLast (tail tail_le)
variable {p : Params} {v : Site} {x : U}

theorem Touch.banks (h : Touch x v) (k : Flat (param v)) : ∃b,Banks (param v) b (vertex (param v)) := by
  obtain ⟨z,hz,hl⟩ := mem_closure_iff_seq_limit.mp h
  apply k.banks
  apply le_of_tendsto ((Shelf.side_reg k.toLargerSide).1.tendsto.comp hl)
  exact Eventually.of_forall fun i => (hz i).1.1.choose_spec.choose_spec.1.band.high

theorem Touch.carry (h : Touch x v) (k : Flat (param v)) (hf : ¬Nonempty (Flight (param v).flipped)) :
    Carry (param v) := by
  obtain ⟨b,hb⟩ := h.banks k
  obtain ⟨z,hz,hl⟩ := mem_closure_iff_seq_limit.mp h
  apply hb.land (P:=param ∘ z) ((mirror_cont k.toLargerSide).tendsto.comp (hl.mono_left tail_le)) _ hf
  intro i
  obtain ⟨⟨a,b,ha,_,_⟩,hc⟩ := (hz i).1
  exact ⟨b,a,ha,hc⟩

theorem Touch.collar (h : Touch x v) (k : Flat (param v)) :
    ∃R,0<R ∧ Stem (param v) (vertex (param v)) R ∧ Free (param v) (vertex (param v)) R ∧
      D (param v) (vertex (param v)) R<0 := by
  let p := param v
  let m := vertex p
  obtain ⟨b,hb⟩ := h.banks k
  obtain ⟨z,hz,hl⟩ := mem_closure_iff_seq_limit.mp h
  choose a ha using fun i => (hz i).1.1
  let d i := (ha i).choose_spec.2.2.some
  have hl' := hl.mono_left tail_le
  have hh := (Shelf.works k.left).tendsto.comp hl'
  have ht := track hb.toWell hh (Eventually.of_forall fun i => (ha i).well)
  obtain ⟨x,hx,hx'⟩ := hb.still.limit hh ht (Eventually.of_forall fun i => (d i).right)
  obtain ⟨R,hr,hs,hu,hd⟩ := hb.still.collar ⟨x,hx'⟩
  have hxr : x<R := hx'.elim (fun e=>e.1.symm ▸ hr) (hu x)
  refine ⟨R,hr,hs,hu,lt_of_le_of_ne ?_ hd⟩
  let w := (model p,m)
  have h₀ := (evalu _ _).symm.trans hb.zero
  have hi := Fence.Port.uniform (w:=w) h₀ (hs.part hr)
  let htr := FlatSheet.focus_trace k.focus
  obtain ⟨H⟩ := htr.sectionFlow
  obtain ⟨r,hr',hray⟩ := FourCycles.Confinement.prod_radius (FourCycles.Confinement.Hopf.hasRay H htr)
  have hR := Fence.Port.uniform (w:=w) h₀ (hs.part hr')
  let ht' := hh.prodMk_nhds ht
  apply le_of_tendsto ((hi.1 R ⟨le_rfl,le_rfl⟩).tendsto.comp ht')
  filter_upwards [hx.eventually (Iio_mem_nhds hxr),ht'.eventually hR.2,
    ((Chambers.Hopf.params.tendsto _).comp ht').eventually hray] with i hi hR hx
  have hv : Span (param (z i)) (a i) (d i).hi R := by
    intro y hy
    rcases le_or_gt r y with he|he
    · exact hR y ⟨he,hy.2⟩
    have hp := (d i).right.ray.pos.trans_le hy.1
    simp only [Function.comp_apply,FourCycles.Flow.field_coefficients,model_field] at hx
    exact hx y (by rwa [abs_of_pos hp]) (d i).right.zero hp
  exact ((ha i).choose_spec.1.after (ha i).choose_spec.2.1 (d i) hi hv).le

def Rising (p : Params) := ∀R>0, ∃I∈Ioo 0 R,0<D p (vertex p) I

theorem rising (h : Focused p)
    (hh : 0<Shelf.grade p ∨ Shelf.grade p=0 ∧ Focused.strength p<5) : Rising p := by
  open FourCycles.Focus.General in
  have ht := FlatSheet.focus_trace h
  have hw := ht.wpos
  have hk : ∃ n, ∃P : FourCycles.Confinement.LyapOrder (field (model p)) (vertex p) n, 0<P.c := by
    rcases hh with hh|⟨he,h₅⟩
    · have he : 0<Hopf.first (model p) (vertex p) := by
        rw [Shelf.grade_eq h] at hh
        exact pos_of_mul_pos_right (h.first.symm ▸ mul_pos h.range.1 hh) (pow_nonneg h.pos.le _)
      have hs : 0<D4 (mode (field (model p)) (vertex p)) := by unfold Hopf.first at he;linarith only [he]
      exact ⟨_,order ht (F4 _) hs.ne',mul_pos (by positivity) hs⟩
    have hz := (Shelf.grade_zero h).mp he
    have hd : D4 (mode (field (model p)) (vertex p))=0 := by simpa [Hopf.first] using hz
    have hs := h.second hz h₅
    exact ⟨_,order ht (F6 _ hd) hs.ne',mul_pos (by positivity) hs⟩
  intro R hR
  obtain ⟨_,P,hP⟩ := hk
  obtain ⟨r,hr,h₁⟩ := Hopf.stable_test P ht (mul_pos hP zero_lt_one) hR
  have hi := h₁.self_of_nhds ((evalu _ _).symm.trans h.zero)
  exact ⟨r,hr,by simpa [Hopf.displacement,model_field] using hi⟩

def Signal (v : Site) := Rising (param v) ∨ Shelf.Pulse v

theorem Touch.finish (h : Touch x v) (k : Flat (param v)) (hf : ¬Nonempty (Flight (param v).flipped))
    (hh : Signal v) : Contact x v := by
  obtain ⟨R,hr,hs,hu,hd⟩ := h.collar k
  refine ⟨h,h.banks k,k.focus,h.carry k hf,R,hs,hd,?_⟩
  rcases hh with hh|⟨L,I,t⟩
  · exact hh R hr
  obtain ⟨x,hx,hx',_⟩ := t.repeller
  have hh := hu _ hx'
  have hI : I<R := by
    by_contra! he
    have hret : Span (param v) (vertex (param v)) R I := fun y hy =>
      t.ret _ ⟨hx.1.le.trans (hh.le.trans hy.1),hy.2⟩
    obtain ⟨y,hy,he⟩ := intermediate_value_Icc he (span_cont t.he hret) ⟨hd.le,t.pos.le⟩
    exact (hu _ ⟨t.he,t.hy,hret y hy,sub_eq_zero.mp he⟩).not_ge hy.1
  exact ⟨I,⟨(t.ret _ ⟨t.lt.le,le_rfl⟩).pos,hI⟩,t.pos⟩

end Chambers.Ascend.Duets
