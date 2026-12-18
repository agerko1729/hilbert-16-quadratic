import DuplexWeight261

/-! The sign of x minus the saddle abscissa is preserved by
the flow. A circuit-free same-source field with this invariant
line cannot have a surrounding cycle. -/
open Set Function
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine
variable {a : Pair} {e : ℝ} {p q : Plane} {K : Set Plane}

theorem same_side (hc : Binest.Circle (a.form e) p K) (hm : a.μ=0) (hn : p.1≠a.ρ)
    (hq : q∈K) : 0<(p.1-a.ρ)*(q.1-a.ρ) := by
  obtain ⟨z,hz,_,_,rfl⟩ := hc.orbit
  obtain ⟨_,⟨s,rfl⟩,hs⟩ := Collar.meet hc.around (v:=(0,1)) (by simp)
  obtain ⟨t,rfl⟩ := hq
  have he : (z s).1=p.1 := by simp [wedge] at hs;linarith only [hs]
  let H := fun t => a.g*(z t).2
  let A := fun t => Real.exp (∫ x in (0:ℝ)..t,H x)
  let F := fun t => A t*((z t).1-a.ρ)
  have hH : Continuous H := continuous_const.mul (continuous_iff_continuousAt.mpr (fun t => (hz t).continuousAt)).snd
  have hF (t : ℝ) : HasDerivAt F 0 t := by
    have ha := (intervalIntegral.integral_hasDerivAt_right (hH.intervalIntegrable 0 t)
      (hH.stronglyMeasurableAtFilter _ _) hH.continuousAt).exp
    have hb := hz t
    rw [field_eval,a.motion,hm] at hb
    have hz' : HasDerivAt (fun t => (z t).1) (-a.g*(z t).2*((z t).1-a.ρ-0*(z t).2)) t := hb.fst
    have hc := ha.mul (hz'.sub_const a.ρ)
    convert! hc using 1
    unfold H;ring
  have h := is_const_of_deriv_eq_zero (fun t => (hF t).differentiableAt) (fun t => (hF t).deriv) s t
  unfold F at h
  rw [he] at h
  have hp (t : ℝ) : 0<A t := Real.exp_pos _
  have hu : 0<A t*((p.1-a.ρ)*((z t).1-a.ρ)) := by
    rw [mul_left_comm,←h,mul_left_comm]
    exact mul_pos (hp s) (mul_self_pos.mpr (sub_ne_zero.mpr hn))
  exact pos_of_mul_pos_right hu (hp t).le

theorem segment_side (h : 0<(p.1-a.ρ)*(q.1-a.ρ)) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    (Flux.ray p (q-p) t).1≠a.ρ := by
  apply sub_ne_zero.mp
  suffices 0<(p.1-a.ρ)*((Flux.ray p (q-p) t).1-a.ρ) from right_ne_zero_of_mul this.ne'
  have he : (p.1-a.ρ)*((Flux.ray p (q-p) t).1-a.ρ) =
      (1-t)*(p.1-a.ρ)^2+t*((p.1-a.ρ)*(q.1-a.ρ)) := by simp [Flux.ray];ring
  rw [he]
  exact Binest.Simul.above (sq_pos_of_ne_zero (left_ne_zero_of_mul h.ne')) h ht

theorem nonzero_skew (hg : a.Good) (hc : 0<a.cross) (he : |a.β|<e)
    (h : Binest.Circle (a.form e) p K) (hd : 0<det (a.form e) p) : a.μ≠0 := by
  intro hm
  have hy : p.2=0 := by by_contra hn; exact (a.saddle hg hc h.zero hn).not_ge hd.le
  have hn : p.1≠a.ρ := by intro he;have ht := a.axis hg h.zero hy;rw [he] at ht;exact hg.2.2.ne ht
  obtain ⟨z,hz,_,⟨T,hT,ht⟩,rfl⟩ := h.orbit
  let A := (jac (a.form e) p).1.2
  let H := fun t => A*Flux.flux (a.rhoV e) p (z t-p)
  have hp : Periodic H T := by intro t;unfold H;rw [ht]
  have hu (t : ℝ) : 0<deriv H t := by
    have hb := same_side h hm hn (mem_range_self t)
    have hh : Flux.smooth (a.rhoV e) p (z t-p) := fun _ hs => smoothRho (segment_side hb hs)
    have hpos : 0<Flux.mean (a.rhoV e) p (z t-p) := by
      apply intervalIntegral.integral_pos zero_lt_one hh.div
      · intro s hs
        exact mul_nonneg hs.1.le (positiveRho (segment_side hb ⟨hs.1.le,hs.2⟩) hg hm hc he).le
      refine ⟨1,⟨zero_le_one,le_rfl⟩,?_⟩
      simpa only [one_mul] using positiveRho (segment_side hb ⟨zero_le_one,le_rfl⟩) hg hm hc he
    have hv := hz t
    rw [field_eval] at hv
    have hj : wedge (vel (a.form e) (z t)) (a.rhoV e (z t))=0 := by simp [rhoV,wedge];ring
    have hw := (Flux.rate hv hh hj).const_mul A
    change HasDerivAt H _ t at hw
    rw [hw.deriv,←mul_assoc]
    exact mul_pos (h.turn (mem_range_self t)) hpos
  exact (strictMono_of_deriv_pos hu (show 0<0+T by simpa using hT)).ne (hp 0).symm
end Chambers.Twin.Pair