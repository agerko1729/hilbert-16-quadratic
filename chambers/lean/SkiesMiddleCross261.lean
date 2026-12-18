import SkiesMiddleMast261

/-! Strict crossings on periodic orbits and on moving
arcs of the compactified circuit. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Mast
open Chambers.Affine Chart Wheel Trine
variable {w : Data} (r : Mast w) (h : w.Roots) {q : Space} {S : Set Space}
    {t i : ℝ} {z : ℝ→Space} {x : ℝ→Plane}
include h

theorem dArc (hz : HasDerivAt z (compact w.f (z t)) t) :
    HasDerivAt (r.arc ∘ z)
      ((w.k*r.alt (z t)-radial w.f (z t))*r.arc (z t)+r.δ*Data.arcQ (z t)) t := by
  have ha : HasDerivAt (fun u=>(z u).1.1) (compact w.f (z t)).1.1 t := hz.fst.fst
  have hb : HasDerivAt (fun u=>(z u).1.2) (compact w.f (z t)).1.2 t := hz.fst.snd
  have hc : HasDerivAt (fun u=>(z u).2) (compact w.f (z t)).2 t := hz.snd
  have hh : HasDerivAt (r.arc ∘ z) (r.arc (compact w.f (z t))) t :=
    (ha.add (hc.const_mul _)).sub (hb.const_mul _)
  apply hh.congr_deriv
  rw [compact,r.velo h];unfold arc edge;dsimp;ring
theorem dLeg (hz : HasDerivAt x (i • vel w.f (x t)) t) :
    HasDerivAt (r.leg ∘ x) (i*(w.k*r.branch (x t)*r.leg (x t)+r.δ*Data.arcQ (x t,1))) t := by
  have h₁ : HasDerivAt (fun t=>(x t).1) (i • vel w.f (x t)).1 t := hz.fst
  have h₂ : HasDerivAt (fun t=>(x t).2) (i • vel w.f (x t)).2 t := hz.snd
  have hh : HasDerivAt (r.leg ∘ x) ((i • vel w.f (x t)).1-w.B*r.a*(i • vel w.f (x t)).2) t :=
    (h₁.add_const ((w.B+r.a)*1)).sub (h₂.const_mul (w.B*r.a))
  apply hh.congr_deriv
  rw [vel,r.velo h (x t,1)];unfold branch leg;dsimp;ring
theorem dGauge (hz : HasDerivAt x (i • vel w.f (x t)) t) :
    HasDerivAt (r.gauge ∘ x) (i*w.k*r.branch (x t)*r.tick (x t,1)) t := by
  have h₂ : HasDerivAt (fun t=>(x t).2) (i • vel w.f (x t)).2 t := hz.snd
  have he := ((r.dLeg h hz).const_mul (-r.σ*r.δ)).add ((h₂.sub_const (1/w.B)).const_mul (r.σ*r.δ^2))
  apply he.congr_deriv
  rw [vel,r.velo h (x t,1)];unfold tick leg;dsimp;ring

theorem cross (hz : HasDerivAt z (compact w.f (z t)) t) (hy : 0<(z t).1.2) (hs : 0≤(z t).2)
    (hb : Gain.Z (z t)<w.B) (hd : r.δ≠0) (he : r.tick (z t)=0) : 0<deriv (r.tick ∘ z) t := by
  have hm : r.arc (z t)=0 := (mul_eq_zero.mp he).resolve_left (mul_ne_zero (neg_ne_zero.mpr r.ne) hd)
  have hv : HasDerivAt (r.tick ∘ z) _ t := (r.dArc h hz).const_mul (-r.σ*r.δ)
  rw [hv.deriv,r.flow,hm]
  linarith only [mul_pos (mul_pos (sq_pos_of_ne_zero hd) (r.gap h hy hs hb))
    (sub_pos.mpr ((div_lt_iff₀ hy).mp hb))]
theorem no_end (hS : Ribbon w.f w.q S) (hq : q∈S) (hp : compact w.f q=0)
    (hd : r.δ≠0) (he : q.2=0) : r.tick q≠0 := by
  have ha : HasDerivAt (fun _ : ℝ=>q) (compact w.f q) 0 := by rw [hp];exact hasDerivAt_const _ _
  have hb : Gain.Z q<w.B := by simp [Gain.Z,he,h.posB]
  intro hi
  have hu := r.cross h ha (h.rotQ hS hq) (hS.mem hq).2 hb hd hi
  simp [comp_def] at hu

theorem sign_side (hS : Ribbon w.f w.q S) (hr : Ribbon.Sided S r.tick) : ∀q∈S,0<r.σ*r.arc q := by
  obtain ⟨v,hv,hh⟩ := r.ray h hS
  have hi (p : Space) : r.tick p= -r.δ*(r.σ*r.arc p) := by unfold tick;ring
  rcases hr with hr|hr
  · have hd := hr v hv
    rw [hi] at hd
    intro q hq
    exact pos_of_mul_pos_right (by rw [←hi];exact hr q hq) (pos_of_mul_pos_left hd hh.le).le
  have hd := hr v hv
  rw [hi] at hd
  intro q hq
  exact pos_of_mul_neg_right (by rw [←hi];exact hr q hq) (neg_of_mul_neg_left hd hh.le).le

theorem circle_sign {G : Set Plane} (hc : Binest.Circle w.f w.q G) {x : Plane} (hx : x∈G) :
    0<r.σ*r.leg x := by
  obtain ⟨z,T,hz,he,hr⟩ := Data.Roots.ribbon_lift hc.orbit hc.zero hc.around
  have hN : ∀v∈range z,0<r.σ*r.arc v := by
    by_cases hd : r.δ=0
    · obtain ⟨v,⟨t,rfl⟩,ht⟩ := r.ray h hr
      let K := fun t=>w.k*r.alt (z t)-radial w.f (z t)
      have hK : Continuous K := by
        have hh := hz.toTrajectory.cont
        unfold K alt edge radial hom;fun_prop
      have hv (u : ℝ) : HasDerivAt (r.arc ∘ z) (K u*r.arc (z u)) u := by
        have hf := r.dArc h (hz.ode u)
        rw [hd,zero_mul,add_zero] at hf;exact hf
      rintro _ ⟨v,rfl⟩
      have hi := Barrier.linear_constant hK hv t v
      simp only [comp_apply] at hi
      apply pos_of_mul_pos_right _ (Barrier.scale_pos K v).le
      linarith only [congrArg (r.σ*·) hi,mul_pos (Barrier.scale_pos K t) ht]
    apply r.sign_side h hr
    apply hr.cut (fun _ _=>r.cTick.continuousAt)
    intro a t ha ht he
    obtain ⟨s,hs⟩ := ha
    exact r.cross h ht (hs ▸ h.rotQ hr (mem_range_self s)) (hs ▸ (hz.interior s).le)
      (hs ▸ h.strictQ hr hz.toTrajectory mem_range_self s) hd he
  obtain ⟨t,rfl⟩ := he.symm.subset hx
  have hh := hN _ (mem_range_self t)
  rw [r.finite _ (hz.interior t).ne',mul_left_comm] at hh
  exact pos_of_mul_pos_right hh (hz.interior t).le
end Chambers.Skies.Median.Mast