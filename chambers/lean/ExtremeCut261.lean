import ExtremeTurn261

/-! The one-way horizontal cut places compact saddle networks in
the projective chart of their pivot. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Extreme
open FourCycles (wedge)
variable {p : Params} {m : Plane} {N : Network (form p)} {z : ℝ → Space} {l t : ℝ} {q : Space}

def y (z : Space) := z.1.2

theorem axis (h : y q = 0) : y (compact (form p) q) = q.2^2 := by
  change q.1.2 = 0 at h
  simp [y,compact,hom,form,h]

theorem pole (h : y q = 0) (hn : q.2 = 0) (hs : q ∈ disk) : compact (form p) q = 0 := by
  change q.1.2 = 0 at h
  have he := hs.1
  simp [h,hn] at he
  simp [compact,radial,hom,form,h,hn]
  rcases he with he|he <;> norm_num [he]

theorem saddle_ne (h : saddle (form p) q) : y q ≠ 0 := by
  intro he
  have h₁ := axis (p:=p) he
  rw [h.2.1] at h₁
  have hn : q.2 = 0 := by simpa [y] using h₁.symm
  rcases h.2.2 with hh|⟨_,hh⟩
  · exact hh.1.ne' hn
  change q.1.2 = 0 at he
  have ht : turn (form p) q.1 * radial (form p) q = -2*(q.1.1^3)^2 := by
    simp [turn,radial,hom,form,he,hn]; ring
  rw [ht] at hh
  exact hh.not_ge (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))

theorem crosses (hz : Trajectory (form p) z) (ht : y (z t) = 0) :
    0 < deriv (y ∘ z) t := by
  have h : HasDerivAt (y ∘ z) (y (compact (form p) (z t))) t := Lyap.Yrate (hz.ode t)
  rw [h.deriv,axis ht]
  exact sq_pos_of_ne_zero (fun hn => hz.moving t (pole ht hn (hz.mem t)))

theorem side (h : N.Pivot m) (hm : m.2 < 0) : ∀ q ∈ N.support, y q < 0 := by
  have hn : N.Sided y := N.sided_of_up (fun _ _ => continuousAt_fst.snd)
    (fun _ h => saddle_ne (N.isSaddle h))
    (fun _ _ _ e t => (Lyap.Yrate (e.orbit.ode t)).differentiableAt)
    (fun _ _ _ e _ he => crosses e.orbit he)
  rcases hn with hn|hn
  · obtain ⟨u,hu,t,_,he⟩ := h.ray (v:=(1,0)) (by simp)
    have hv : 0 ≤ u.2 := by
      rcases hu with h'|⟨a,b,z,e,s,rfl⟩
      · exact (N.isSaddle h').1.2
      · exact (e.orbit.mem _).2
    have hd := congrArg Prod.snd he
    simp [Sense.vector] at hd
    exact ((hn _ hu).not_ge (by unfold y; linarith [mul_nonpos_of_nonneg_of_nonpos hv hm.le])).elim
  exact hn

def only (p : Params) (m : Plane) : Prop :=
  ∀ a, vel (form p) a = 0 → tr (form p) a ^ 2 < 4*det (form p) a → a = m

theorem Bound.no_circuit (b : Bound p m l) (ho : only p m)
    (hi : ¬badInfinity (form p)) (hs : SimpleZeros (form p)) : ¬circuit (form p) := by
  intro he
  obtain ⟨N⟩ := network_of_circuit he
  have h := N.pivot_of_one hi hs ho
  have ht := side h b.below
  exact N.strict_no (energy p m l) (fun q hq => energy_cont (ht _ (N.knot_mem hq)).ne)
    (fun _ _ _ e => b.grows e.orbit (fun t => ht _ (N.track_mem e t)) (h.angular e))

theorem Bound.no_orbit {P : ℝ} (b : Bound p m l) (ho : only p m)
    (h : ClosedOrbit (form p) z P) : False := by
  obtain ⟨a,ha⟩ := Wheel.round_orbit h
  have he := ho a ha.zero ha.focus
  subst a
  obtain ⟨j,_,u,hu⟩ := ha.covers (v:=(1,0)) (by simp)
  have hd : y (z u) < 0 := by
    have hd := congrArg Prod.snd hu
    simp [affine,comp_apply] at hd
    have hh := (div_eq_iff (h.interior u).ne').mp hd
    unfold y
    rw [hh]
    exact mul_neg_of_neg_of_pos b.below (h.interior u)
  apply h.no_increase (energy p m l)
  apply b.grows h.toTrajectory
  · intro t
    obtain ⟨s,hs,ht⟩ := h.periodic.exists_mem_Ioc h.pos u t
    by_contra! hn
    have hh := FourCycles.Excursion.upcross (f:=y ∘ z) hs.1
      (fun v _ => (Lyap.Yrate (h.ode v)).differentiableAt)
      (fun _ _ he => crosses h.toTrajectory he) hn
    rw [ht] at hd
    exact hd.not_ge hh.le
  · intro t
    have hw := h.interior t
    have he : Sense.vector m (z t) = (z t).2 • (affine (z t)-m) := by
      ext <;> simp [Sense.vector,affine] <;> field_simp
    have hg := ha.turns (affine (z t)) (mem_range_self t) (h.toTrajectory.affine_moving hw.ne')
    rw [he,hom_affine hw.ne']
    convert mul_pos (pow_pos hw 3) hg using 1
    simp only [wedge,Affine.wedge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring

end Chambers.Extreme
