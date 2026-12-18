import AscendShelf261
import AscendTerraceTwin261

/-! The three strict tests on the trace sheet persist
jointly in the homogeneous data, forcing and margin. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Shelf
open FourCycles (Params)
open FourCycles.Confinement (HasRay)
open Bautin (model)
variable {p : Params} {v : Site} {r L X R : ℝ}

theorem pure_near {f : Coeff} (hp : Bautin.Sky.Pure f) (hi : ¬badInfinity f) :
    ∀ᶠ g in 𝓝 f, Bautin.Sky.Pure g := by
  have hf : LeadingRegular f := by
    intro x hx he
    exact hi ⟨x,hx,by simp [ang,he],.inl he⟩
  obtain ⟨R,_,hR⟩ := Zeros.uniform_bound hf
  have hs : ∀ᶠ g in 𝓝 f,∀ x∈Metric.closedBall (0:Plane) R,vel g x=0 → 0<det g x := by
    apply (isCompact_closedBall (0:Plane) R).eventually_forall_of_forall_eventually
    intro x _
    by_cases hx : vel f x=0
    · have hc : ContinuousAt (fun z : Coeff × Plane => det z.1 z.2) (f,x) := by unfold det;fun_prop
      exact (hc.eventually_mem (Ioi_mem_nhds (hp x hx))).mono fun _ h _ => h
    have hc : ContinuousAt (fun z : Coeff × Plane => vel z.1 z.2) (f,x) := by unfold vel hom;fun_prop
    exact (hc.eventually_ne hx).mono fun _ h h' => (h h').elim
  filter_upwards [hs,hR] with g hg hs x hx
  exact hg x (hs hx) hx

theorem fixed_ray {a : Site → Plane} {v : Site} (hq : 0<v.1.1) (ha : AnalyticAt ℝ a v)
    (hr : HasRay (form v).field (a v) r) (he : (form v).field.eval (a v)=0) :
    ContinuousAt (fun u => FourCycles.Confinement.delta (form u).field (a u) r) v :=
  (regular_ray (smooth hq) ha hr he).1.continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id)

theorem fixed_band {a : Site → Plane} {v : Site} (hq : 0<v.1.1) (ha : AnalyticAt ℝ a v)
    (hr : ∀ r∈Icc L R, HasRay (form v).field (a v) r) (he : (form v).field.eval (a v)=0) :
    ∀ᶠ u in 𝓝 v, ∀ r∈Icc L R, HasRay (form u).field (a u) r := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro y hy
  have hv : ContinuousAt (fun z : Site × ℝ => (z.2,z.1)) (v,y) := by fun_prop
  exact hv.eventually (regular_ray (smooth hq) ha (hr _ hy) he).2

theorem focus (h : LargerSide (form v)) (hb : 0<(form v).β)
    (hp : Bautin.Sky.Pure (model (form v))) (hh : v.2.2.2=0) : Focused (form v) := by
  let p := form v
  have hg : 0<p.A := h.pos
  have hα : p.R p.A=0 := (height_eq h.hp).trans ((height_form v).trans hh)
  have he : p.field.eval (vertex p)=0 := by
    have hv : p.xNull p.A= -p.t := by rw [p.xNull_eq];field_simp [hg.ne']
    rw [vertex,←hv,p.field_nullcline hg.ne',hα];rfl
  have hz : p.α=0 := by simp [Params.α,hα]
  exact ⟨⟨h.hp,h.left,sub_pos.mpr h.right,hz,h.theta,hb⟩,
    (determinant p _).trans_gt (hp _ ((evalu _ _).symm.trans he))⟩

theorem tests {a : Site → Plane} (hq : 0<v.1.1) (ha : AnalyticAt ℝ a v)
    (s : Dip (form v) (a v) L X) (t : Span (form v) (a v) X R) :
    ∀ᶠ w in 𝓝 v, (form w).field.eval (a w)=0 →
      Dip (form w) (a w) L X ∧ Span (form w) (a w) X R := by
  filter_upwards [fixed_band hq ha s.ret s.he,fixed_band hq ha t.ray s.he,
    ha.continuousAt.snd.eventually_mem (Ioi_mem_nhds s.hy),
    (fixed_ray hq ha (s.ret _ ⟨le_rfl,s.lt.le⟩) s.he).eventually_mem (Iio_mem_nhds s.neg),
    (fixed_ray hq ha (s.ret _ ⟨s.lt.le,le_rfl⟩) s.he).eventually_mem (Ioi_mem_nhds s.pos),
    (fixed_ray hq ha (t.ray _ ⟨t.lt.le,le_rfl⟩) s.he).eventually_mem (Iio_mem_nhds t.outer)]
      with w hs ht hy h₁ h₂ h₃ he
  exact ⟨⟨he,hy,s.lt,hs,h₁,h₂⟩,t.lt,ht,h₂,h₃⟩

def Active (v : Site) : Prop :=
  LargerSide (form v) ∧ 0<(form v).β ∧ model (form v)∈U ∧ ∃ m, Nonempty (Stack (form v) m)

theorem collar (h : TwinTest (form v)) :
    ∀ᶠ w in 𝓝 v, (w.2.2.2=0 → TwinTest (form w)) ∧ (0<w.2.2.2 → Active w) := by
  obtain ⟨L,X,R,s,t⟩ := h.tests
  have hq : 0<v.1.1 := h.range.left
  obtain ⟨a,ha,hr,hz,_⟩ := branch hq h.range.pos h.focus.zero h.focus.positive
  have h₁ := tests hq (vertex_good hq) s t
  have h₂ := tests hq hr (ha.symm ▸ s) (ha.symm ▸ t)
  have h₃ := Limit.simple_no_circuit (fun x hx => (h.pure x hx).ne') h.range.infinity h.clear
  filter_upwards [valid h.range h.focus.amplitude,(works hq).eventually (pure_near h.pure h.range.infinity),
    (works hq).eventually h₃,h₁,h₂,hz] with w hw hp hc h₁ h₂ hz
  constructor
  · intro he
    have hf := focus hw.1 hw.2 hp he
    obtain ⟨s,t⟩ := h₁ hf.zero
    refine ⟨hw.1,hf,hp,hc,?_,L,X,R,s,t⟩
    by_contra! hn
    obtain ⟨_,_,hr,hh⟩ := s.repeller
    exact (hf.falls hn hr).not_ge hh
  intro he
  obtain ⟨s,t⟩ := h₂ hz
  obtain ⟨b⟩ := t.light hw.1 hz s.hy ⟨(s.ret _ ⟨le_rfl,s.lt.le⟩).pos,s.lt⟩ s.neg ((height_form w).trans_gt he)
  exact ⟨hw.1,hw.2,b.full_regular hw.1 hw.2.le hc,_,⟨b⟩⟩

end Chambers.Ascend.Shelf