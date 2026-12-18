import OvalEnds261

/-! Lower-orbit absence is open relative to rectangular charts even
    when the upper equilibrium is weak or an upper orbit is neutral. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence
open Offset (Raw)
open Tests (chart)
variable {p : Raw} {m n : Plane}

theorem Oval.damping (h : Oval p) (hb : p.B≤0) (hy : 0<m.2)
    (hm : Carries p m) : 0<p.d := by
  obtain ⟨_,⟨z,hz,hn,⟨T,hT,hper⟩,rfl⟩,hs⟩ := hm
  let L : FourCycles.Loop (chart p).field := ⟨z,hz,hn,T,hT,hper⟩
  have hG : (field p.make).PeriodicOrbit (range z) := by
    rw [Tests.spec];exact ⟨z,hz,hn,⟨T,hT,hper⟩,rfl⟩
  have hS := ((side hG hs).resolve_right (fun hh => hy.not_gt hh.1)).2
  obtain ⟨s,he⟩ := FourCycles.Perko.Chart.damping_zero L
  let y := (z s).2
  have hy : 0<y := hS _ (mem_range_self s)
  change p.d+p.B*y-(1+2*p.q)*p.g/y=0 at he
  have hi : 0<(1+2*p.q)*p.g/y :=
    div_pos (mul_pos (by linarith only [h.lo]) h.offset) hy
  linarith only [he,hi,mul_nonpos_of_nonpos_of_nonneg hb hy.le]

theorem Ends.negative (h : Ends p m n) (hb : p.B≤0) (ht : 0≤tr p.make m) : ¬Carries p n := by
  intro hc
  have hd := h.toOval.opp.damping hb h.opp.high hc.opp
  change 0< -p.d at hd
  have hx := (h.lone ht).west
  simp [tr,Raw.make] at ht
  linarith only [ht,hx,hd,mul_neg_of_pos_of_neg h.lo hx,mul_nonpos_of_nonpos_of_nonneg hb h.high.le]

theorem Ends.stays_absent (h : Ends p m n) (hn : tr p.make n≠0) (ha : ¬Carries p n) :
    ∀ᶠ g in 𝓝 p.make, ∀ k : Raw, k.make=g → ∀ u : Plane, u.2<0 → ¬Carries k u := by
  let S := {z : Space | 0<(affine z).2}
  have hm (z : Space) (hi : 0<z.2) (hp : 0<(affine z).2) : S ∈ 𝓝 z :=
    (Ridge.affine_cont hi).snd.preimage_mem_nhds (Ioi_mem_nhds hp)
  have hS (z : ℝ → Space) (T : ℝ) (hz : ClosedOrbit p.make z T) : ∃ t, S ∈ 𝓝 (z t) := by
    have hp := hz.projects
    have hh := side hp (h.surrounds_only ha hp)
    have hr := (hh.resolve_right (fun e => h.high.not_gt e.1)).2 _ (mem_range_self (0:ℝ))
    exact ⟨0,hm (z 0) (hz.interior 0) hr⟩
  have hW (z : Space) (hz : Limit.weak p.make z) : S ∈ 𝓝 z := by
    have he := (finite_zero hz.2.1.ne' hz.1.2).2
    have e := (h.list _ he).resolve_right (fun e => hn (e ▸ hz.2.2.2))
    exact hm _ hz.2.1 (by rw [e];exact h.high)
  filter_upwards [Limit.simple_capture (W:=fun _ => S) h.simple h.toOval.infinity h.free hS hW]
    with g hg k ek u hu hh
  subst g
  obtain ⟨G,hG,hs⟩ := carries_iff.mp hh
  have hr := ((side hG hs).resolve_left (fun he => hu.not_gt he.1)).2
  obtain ⟨z,T,hz,he⟩ := Lift.of_periodic hG
  have hn (t : ℝ) : z t ∉ S := (hr _ (Wheel.lift_eq he ▸ mem_range_self t)).not_gt
  rcases hg z T hz with ⟨t,ht⟩|⟨_,_,ht⟩
  · exact hn t ht
  exact hn 0 (ht (mem_range_self 0))
end Chambers.Fence
