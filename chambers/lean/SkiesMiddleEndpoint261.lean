import SkiesMiddleMore261
import SkiesMiddleBand261

/-! A source with a lone return in the rectified chart
lifts to a nonexpanding closed orbit. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Chart Wheel Trine
def Works (w : Data) := ∃ t,Double (atRate w t)
def seen (w : Data) : Set ℝ := {t | 0<t ∧ Wake (atRate w t)}
variable {w : Data} {s t : ℝ}

theorem rt_add (w : Data) (t : ℝ) : atRate w (rate w+t)=w.skew t := by rw [atRate,add_sub_cancel_left]
theorem reuse (w : Data) (t : ℝ) : Works (atRate w t) ↔ Works w := by simp only [Works,reset]
theorem Double.works (h : Double w) : Works w := ⟨rate w,by rwa [rt_self]⟩

variable (h : w.Roots)
include h
theorem exclusive_closed (ht : tr w.f w.q^2≤4*det w.f w.q) : w.phase<0 ∧ tr w.f w.p<0 ∧ 0<tr w.f w.r := by
  have he : w.phase<0 := lt_of_not_ge (fun hv=>ht.not_gt (h.inner (h.after_gate hv)).2)
  have hl := h.turn (-w.d)
  have hp := (hl.left_needs (hl.weak_west (add_neg_cancel _))).1
  rw [Data.skew_phase] at hp
  have hr := h.turn (w.U₂ w.v)
  have ht : (w.skew (w.U₂ w.v)).U₂ (w.skew (w.U₂ w.v)).v=0 := by
    change (w.skew (w.U₂ w.v)).U₂ w.v=0
    rw [Data.skew_rate,sub_self]
  have hq := (hr.right_needs (hr.weak_east ht)).1
  rw [Data.skew_phase] at hq
  rw [h.west_sign,h.east_sign]
  exact ⟨he,div_neg_of_neg_of_pos (by linarith only [he,hp]) h.posA,div_pos (by linarith only [he,hq]) h.v⟩


theorem wraps_closed (ht : tr w.f w.q^2≤4*det w.f w.q) (G : Set Plane) (hG : (field w.f).PeriodicOrbit G) :
    FourCycles.Surrounds G w.q := by
  obtain ⟨q,⟨hz,hd⟩,hh,_⟩ := FourCycles.periodic_orbit_mark hG
  rw [field_trace,field_det] at hd
  have hp := (exclusive_closed h ht).1
  rcases h.marks ((field_eval _ _).symm.trans hz) (by linarith only [hd,sq_nonneg (tr w.f q)]) with rfl|rfl|rfl
  · exact (hp.not_gt (h.west_need hG hh).1).elim
  · exact hh
  exact (hp.not_gt (h.east_need hG hh).1).elim


theorem not_weak (ht : tr w.f w.q^2≤4*det w.f w.q) (hv : 0<tr w.f w.q) (p : Space) : ¬Limit.weak w.f p := by
  rintro ⟨hp,hw,hd,hh⟩
  obtain ⟨_,hl,hr⟩ := exclusive_closed h ht
  rcases h.marks (finite_zero hw.ne' hp.2).2 hd.le with he|he|he <;> rw [he] at hh
  · exact hl.ne hh
  · exact hv.ne' hh
  exact hr.ne' hh

omit h in
private theorem abstract_tip (k m c d e j t : ℝ) :
  (⟨k,m,c,d,e,j,1⟩ : FourCycles.Perko.Chart).tipped t=⟨k,m+t,c,d,e,j+t*1,1⟩ := rfl
omit h in
private theorem concrete_tip (w : Data) (t : ℝ) :
    w.profileC.tipped t=⟨w.k,w.m+t,w.f 5,w.D,w.f 2,w.f 0+t*1,1⟩ :=
  abstract_tip _ _ _ _ _ _ _
omit h in
private theorem raw_tip (f : Coeff) (hf : Rect f) (ht : f 6=1) (t : ℝ) :
  Tilt.move f t 0=f 0+t*1 ∧ Tilt.move f t 2=f 2 ∧ Tilt.move f t 5=f 5 := by
  rw [Tilt.spec hf,ht];exact ⟨rfl,rfl,rfl⟩
theorem rt_tip (t : ℝ) : (atRate w (rate w+t)).profileC=w.profileC.tipped t := by
  rw [rt_add]
  have hm : (w.skew t).m=w.m+t := by unfold Data.m Data.skew Data.N;ring
  obtain ⟨hu,he,hf⟩ := raw_tip w.f h.chart.1 (w.param 1) t
  rw [concrete_tip]
  unfold Data.profileC
  rw [hm,h.tilt,hu,he,hf]
  rfl

theorem mark_ray : w.profileC.field.eval w.q=0 := by rw [←h.spec,field_eval,h.zn.2.1]
theorem mark_trace (hv : 0<tr w.f w.q) : 0<w.profileC.field.trace w.q := by rwa [←h.spec,field_trace]
theorem level_ray : 0<w.q.2 := center_level h
theorem Wake.ray (ha : Wake w) : ∃x,Ray.Cross w.profileC.field w.q x := by
  obtain ⟨G,hG⟩ := ha
  obtain ⟨x,hx,_⟩ := Ray.of_periodic (mark_ray h) (h.spec ▸ hG.orbit) hG.around
  exact ⟨x,hx⟩
theorem alone (ha : ¬ Works w) (hu : 0<test w) (ht : 0<tr w.f w.q) : ¬Ray.Twice w.profileC.field w.q := by
  rw [←h.spec]
  exact fun hv=>ha (Double.of_pair h ht hu hv).works
theorem Wake.marked (ha : Wake w) (hv : ¬ Works w) (hu : 0<test w) (ht : 0<tr w.f w.q) :
    ∃p∈disk,Limit.pointed w.f p := by
  obtain ⟨x,hx⟩ := ha.ray h
  have he := mark_ray h
  have hm := level_ray h
  have hd := hx.ceiling he hm (mark_trace h ht) (alone h hv hu ht)
  obtain ⟨G,_,_,hh⟩ := hx.realize he hm
  rw [←h.spec] at hh hd
  obtain ⟨z,T,hz,ho⟩ := Lift.of_periodic hh.1
  rw [←lift_eq ho] at hh
  rw [Return.multiplier hz hh] at hd
  exact ⟨z 0,hz.mem 0,z,T,hz,hd,rfl⟩
theorem Wake.rises (ha : Wake w) (hv : ¬Works w) (hu : 0<test w) (ht : 0<tr w.f w.q) :
    ∃t∈seen w,rate w<t := by
  obtain ⟨x,hx⟩ := ha.ray h
  have hp : 0<rate w := (mul_pos h.hC ht).trans_eq h.tq
  have hh : ∀ᶠ t in 𝓝 (0:ℝ),0<rate w+t := (continuousAt_const.add continuousAt_id).eventually_const_lt (by simpa using hp)
  have hn : ∀ᶠ t in 𝓝 (0:ℝ),¬ Ray.Twice (w.profileC.tipped t).field w.q := by
    filter_upwards [hh] with t hs
    rw [←rt_tip h t]
    exact alone (at_roots h _) (mt (reuse _ _).mp hv) hu (at_pos h hs)
  have hs := hx.extends (mark_ray h) (level_ray h) (mark_trace h ht) hn
  obtain ⟨t,ht,hv⟩ := (eventually_mem_nhdsWithin.and hs).exists
  rw [←rt_tip h t] at hv
  have hr := at_roots h (rate w+t)
  obtain ⟨G,hG,hr'⟩ := hv
  refine ⟨rate w+t,⟨add_pos hp ht,G,?_,hr',hr.zn.2.1⟩,lt_add_of_pos_right _ ht⟩
  rwa [hr.spec]
end Chambers.Skies.Median