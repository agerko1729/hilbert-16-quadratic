import DuplexRawEven261

/-! Nearby marked equilibria and the sign of the trace below
the Hopf sheet, uniformly in all five coefficients. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Fence.Port
open FourCycles (Params)
open Two (model Bay Below spec quartic)
open Ascend (vertex)
variable {p : Params} {m : Plane}

structure Outline (p : Params) (m : Plane) : Prop extends Bay p where
  down : Below p
  zero : p.field.eval m=0
  high : 0<m.2
  det : 0<p.field.det m
  only : ∀ v,p.field.eval v=0 → 0<v.2 → v=m

theorem Strong.outline (h : Strong p m) : Outline p m := ⟨h.toBay,h.down,h.zero,h.high,h.det,h.only⟩
theorem Wall.outline (h : Wall p) : Outline p (vertex p) := ⟨h.bay,h.down,h.focus.zero,h.bay.A,h.focus.positive,h.only⟩
theorem Outline.cold (h : Outline p m) (hr : p.R p.A<0) : Strong p m := by
  have ht : p.field.trace m<0 := by
    rcases lt_trichotomy (p.field.trace m) 0 with ht|ht|ht
    · exact ht
    · exact ((div_pos (neg_pos.mpr hr) (add_pos zero_lt_one h.A)).ne'
        (Ascend.vertex_eq h.toBay.ascend h.zero h.high ht).2).elim
    exact (hr.not_gt (Two.front h.toBay.range h.q (fun z hz hy => (h.only _ hz hy).symm ▸ ht))).elim
  exact ⟨h.toBay,h.down,h.zero,h.high,h.det,ht,h.only⟩

theorem below_test (h : Bay p) (hl : ∀ z,p.field.eval z=0 → z.2<0 → z.2< -1) : Below p := by
  intro y hy
  by_contra! hn
  have hc : Continuous (quartic p) := by unfold quartic;fun_prop
  have h₀ : 0<quartic p 0 := by
    have := h.A;have := h.q;have := h.t;simp [quartic];positivity
  have hv : quartic p y≤0 := by rw [Two.value hy.2.ne];exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hy.2.le hc.continuousOn ⟨hv,h₀.le⟩
  have hh := hx.2.lt_of_ne (fun ht => h₀.ne' (ht ▸ he))
  rw [Two.value hh.ne] at he
  have hr := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hh.ne)
  exact (hy.1.trans hx.1).not_gt (hl (p.xNull x,x) (by rw [p.field_nullcline hh.ne,hr];rfl) hh)

theorem Outline.near (h : Outline p m) : ∃ b : Coeff → Plane,b (model p)=m ∧
    ContinuousAt b (model p) ∧ ∀ᶠ f in 𝓝 (model p),∀q,Bay q → model q=f → Outline q (b f) := by
  have he : vel (model p) m=0 := (Ascend.evalu _ _).symm.trans h.zero
  have hd : 0<Chambers.det (model p) m := by rw [←field_det,spec];exact h.det
  obtain ⟨b,hb⟩ := Zeros.branch_exists he hd.ne'
  have hl : LeadingRegular (model p) := by
    intro z hz hv
    have hh : ¬badInfinity (model p) := h.toBay.ascend.infinity
    exact hh ⟨z,hz,by simp [ang,hv],Or.inl hv⟩
  obtain ⟨R,_,hR⟩ := Zeros.uniform_bound hl
  have hu : ∀ᶠ f in 𝓝 (model p),∀z∈Metric.closedBall (0:Plane) R, vel f z=0 → z=b f ∨ z.2< -1 := by
    apply (isCompact_closedBall (0:Plane) R).eventually_forall_of_forall_eventually
    intro z _
    by_cases hz : vel (model p) z=0
    swap
    · have hc : Continuous (fun v : Coeff × Plane => vel v.1 v.2) := by unfold vel hom;fun_prop
      filter_upwards [hc.continuousAt.eventually_ne hz] with u hh he'
      exact (hh he').elim
    have hz' := (Ascend.evalu p z).trans hz
    rcases lt_or_gt_of_ne (h.toBay.off hz') with hn|hn
    · have hh := (h.toBay.down h.down hz' hn).1
      filter_upwards [continuousAt_snd.snd.eventually_mem (Iio_mem_nhds hh)] with u hu _
      exact .inr hu
    rw [h.only z hz' hn]
    filter_upwards [hb.unique] with u hu hz'
    exact .inl (hu hz').symm
  have ht := (continuousAt_id.prodMk hb.continuous).tendsto
  rw [hb.start] at ht
  refine ⟨b,hb.start,hb.continuous,?_⟩
  filter_upwards [hu,hR,hb.solves,ht.snd_nhds.snd_nhds.eventually (Ioi_mem_nhds h.high),
    ht.eventually (Zeros.det_continuous.continuousAt.eventually_mem (Ioi_mem_nhds hd))] with f hh hR' hz hy hd' q hq heq
  subst f
  have ha (z : Plane) (he : q.field.eval z=0) : z=b (model q) ∨ z.2< -1 :=
    hh z (hR' ((Ascend.evalu _ _).symm.trans he)) ((Ascend.evalu _ _).symm.trans he)
  have ha' : Below q := below_test hq (fun z he hneg => (ha z he).resolve_left (fun e => by rw [e] at hneg;exact hy.not_gt hneg))
  exact ⟨hq,ha',(Ascend.evalu _ _).trans hz,hy,by rw [←spec,field_det];exact hd',
    fun z he hp => (ha z he).resolve_right (by linarith only [hp])⟩
end Chambers.Fence.Port