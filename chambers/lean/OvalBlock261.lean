import OvalFold261
import OvalTouch261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence
open Offset (Raw)
open Tests (chart)
open FourCycles (launch rayReturn)
variable {p : Raw} {m n : Plane}

theorem Ends.wing (h : Ends p m n) (hb : p.B<0) (hm : tr p.make m<0) (hr : Carries p m) : Wing p m :=
  ⟨h.toOval,hb,h.high,by rw [←Tests.spec,field_eval];exact h.top,
    by rw [←Tests.spec,field_trace];exact hm,hr⟩
theorem Wing.alone (h : Wing p m) (hn : n.2<0) : ¬Carries p n := by
  have hd := h.toOval.damping h.west.le h.high h.orbit
  intro hh
  have he := h.toOval.opp.damping h.west.le (neg_pos.mpr hn) hh.opp
  exact hd.not_gt (neg_pos.mp he)

theorem shear_limit (p : Raw) : Tendsto (fun t => (shear p t).make) (𝓝 0) (𝓝 p.make) := by
  have hc : Continuous (fun t => (shear p t).make) := by unfold shear Raw.make;fun_prop
  simpa using hc.tendsto 0

theorem Ends.no_left (h : Ends p m n) (hb : p.B<0) (hm : tr p.make m<0)
    (hn : tr p.make n≠0) (ha : Carries p m) (hc : neutral p.make) :
    ∀ᶠ t in 𝓝[<] (0:ℝ), ¬Carries (shear p t) m := by
  have w := h.wing hb hm ha
  obtain ⟨G,P,r,hr,hd⟩ := (Return.neutral_iff_return _).mp hc
  have hall (H : Set Plane) (he : (field p.make).PeriodicOrbit H) := h.surrounds_only (w.alone h.low) he
  obtain ⟨x,hx,hM,hh,hd,hc,hu⟩ := w.fold (hall G hr.1) (Tests.spec p ▸ hr) hd
  have hneg := ChamberInputs.tipped_disappears w.station w.high hx hh hd hc
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hneg
  have hv : ((field p.make).eval (launch m x)).2 ≠ 0 := by
    rw [Tests.spec,FourCycles.Perko.Chart.launch_vertical w.station]
    exact (mul_pos hx h.high).ne'
  have h' := Tests.near_ray (h.strong hm.ne hn) h.toOval.infinity h.free
    (fun H hH => hu H (Tests.spec p ▸ hH) (hall H hH)) hr.1 hM hv (inter_mem (Ioi_mem_nhds hx) hV)
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds hU,
    ((shear_limit p).eventually h').filter_mono nhdsWithin_le_nhds] with t ht ht' hT ho
  obtain ⟨H,hH,hS⟩ := carries_iff.mp ho
  obtain ⟨y,⟨hy,hy'⟩,hL⟩ := hT H hH
  rw [Tests.spec,shear_top] at hH
  have he := ((chart p).tipped_stationary t m).mpr w.station
  have hf := FourCycles.Confinement.periodic_fixed hH hS he ((chart p).tipped t).hor_T hy hL
  exact (hUV (show (t,y) ∈ U ×ˢ V from ⟨ht',hy'⟩) ht).ne hf
end Chambers.Fence
