import SkiesProfile261

/-! A periodic image enclosing an extreme equilibrium, with no
assumption of isolation, gives a return ribbon at that same equilibrium. -/
open Set Filter Function
noncomputable section
namespace Chambers.Trine.Data.Roots
open Chambers.Affine Chart Skies Wheel
variable {w : Data} (h : w.Roots) {G : Set Plane}

theorem ribbon_lift {f : Coeff} {u : Plane} (hp : (field f).PeriodicOrbit G)
    (he : vel f u=0) (hs : FourCycles.Surrounds G u) :
    ∃ z T, ClosedOrbit f z T ∧ range (affine ∘ z)=G ∧ Ribbon f u (range z) := by
  obtain ⟨z,T,hz,heq⟩ := Lift.of_periodic hp
  have hh := Wheel.lift_eq heq
  have hu : FourCycles.Surrounds (range (affine ∘ z)) u := hh.symm ▸ hs
  obtain ⟨a,_,ha,_,hk⟩ := hz.encloses
  rw [←hk u he hu] at ha
  obtain ⟨p,hp'⟩ := round_orbit hz
  have hq : Round f u (range (affine ∘ z)) :=
    ⟨he,ha,hp'.size,hu.1,hp'.through,hp'.saddle,fun _ hm _ => turns_on_orbit hz.projects he hu hm,hp'.closed⟩
  exact ⟨z,T,hz,hh,.inl ⟨z,T,hz,hq,rfl⟩⟩

include h
theorem west_need (hp : (field w.f).PeriodicOrbit G) (hs : FourCycles.Surrounds G w.p) :
    0 < w.phase ∧ w.d < 0 ∧ ∀ x ∈ G, w.B < x.2⁻¹ := by
  obtain ⟨z,T,hz,he,hr⟩ := ribbon_lift hp h.zn.1 hs
  refine ⟨h.upper_phase hr,h.high hr,?_⟩
  intro x hx
  obtain ⟨t,rfl⟩ := he.symm.subset hx
  have ht := neg_lt_neg_iff.mp (h.strict hr hz.toTrajectory mem_range_self t)
  simpa only [affine,comp_apply,inv_div,Gain.Z] using ht

theorem east_need (hp : (field w.f).PeriodicOrbit G) (hs : FourCycles.Surrounds G w.r) :
    0 < w.phase ∧ 0 < w.U₂ w.v ∧ ∀ x ∈ G, x.2<0 := by
  obtain ⟨z,T,hz,he,hr⟩ := ribbon_lift hp h.zn.2.2 hs
  refine ⟨h.lower_phase hr,h.low hr,?_⟩
  intro x hx
  obtain ⟨t,rfl⟩ := he.symm.subset hx
  exact div_neg_of_neg_of_pos (h.rot₂ hr (mem_range_self t)) (hz.interior t)

theorem signed_west : Tests.Signed (field w.f) w.p (-1) := by
  rw [h.spec]
  have hy : 0 < w.p.2 := by rw [w.pole]; exact one_div_pos.mpr h.posA
  apply h.west.signed hy
  intro G hp hs
  obtain ⟨hr,hd,hu⟩ := h.west_need (h.spec.symm ▸ hp) hs
  have ht := neg_of_mul_neg_right (h.tp.trans_lt hd) h.posA.le
  have hb : Model.poly w.profileC w.B < 0 := by
    obtain ⟨z,hz,hm,⟨T,hT,hper⟩,rfl⟩ := hp
    let L : FourCycles.Loop w.profileC.field := ⟨z,hz,hm,T,hT,hper⟩
    obtain ⟨t,hk⟩ := FourCycles.Perko.Chart.damping_zero L
    have hv := hu _ (mem_range_self t)
    have he := h.west.damp _ (h.posB.trans hv)
    change w.profileC.damping (z t).2 = 0 at hk
    rw [inv_inv,hk,mul_zero] at he
    exact h.above hr.le hv (neg_eq_zero.mp he.symm)
  refine ⟨by rw [←h.spec,field_trace];exact ht,?_,?_,?_⟩
  · change Model.poly w.profileC (-(-w.B))<0
    rwa [neg_neg]
  · change 0 < Model.poly w.profileC w.A
    rw [w.poly₁,U₁,sub_self,zero_mul,zero_add];exact neg_pos.mpr hd
  intro x hx
  exact ⟨h.posB.trans (hu x hx),by change -(-w.B)<_;rw [neg_neg];exact hu x hx⟩

theorem signed_east : Tests.Signed (field w.f) w.r 1 := by
  rw [h.spec]
  apply turn_signed
  have hy : 0 < (-w.r).2 := by rw [w.mark];exact neg_pos.mpr (div_neg_of_neg_of_pos (by norm_num) h.v)
  apply h.east.signed hy
  intro G hp hs
  let u := turnChange (turned w.profileC)
  have hk : turned (turned w.profileC) = w.profileC := by simp [turned]
  have hm : u.map (-w.r)=w.r := by rw [turn_apply,neg_neg]
  have hG := u.periodic hp
  have hc := FourCycles.Conjugacy.surrounds_map u.map hs
  rw [hm] at hc
  have he : (field w.f).PeriodicOrbit (u.map '' G) := by
    rw [h.spec]
    exact (congrArg (fun a : FourCycles.Perko.Chart => a.field.PeriodicOrbit (u.map '' G)) hk).mp hG
  obtain ⟨hr,hd,hu⟩ := h.east_need he hc
  have ht := pos_of_mul_pos_right (h.tv.symm ▸ hd) h.v.le
  refine ⟨?_,h.below hr.le,?_,?_⟩
  · rw [turn_trace,←h.spec,field_trace]; exact neg_neg_of_pos ht
  · change 0 < Model.poly (turned w.profileC) w.v
    rwa [w.poly₂]
  intro x hx
  have hv := hu _ (mem_image_of_mem u.map hx)
  rw [turn_apply] at hv
  have hj := inv_pos.mpr (neg_neg_iff_pos.mp hv)
  exact ⟨hj,(neg_neg_of_pos h.hC).trans hj⟩

end Chambers.Trine.Data.Roots
