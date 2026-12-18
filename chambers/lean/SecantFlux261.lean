import SecantCut261

/-! Weighted divergence on each open cut half-plane.
Uncut weak marks on opposite sides cannot belong to the
same network. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Dulac.SplitCut
open FourCycles (wedge)
open Angle (along)
variable {f : Coeff} (C : SplitCut f) {N : Network f} {z : ℝ → Space} {T : ℝ}
variable {p q m : Plane}

theorem nonneg (h : 0 < V C.v m * V C.v p) :
    0 ≤ Flux.div (force f C.beta C.v m) p ∧
      (p.2 ≠ 0 → 0 < Flux.div (force f C.beta C.v m) p) := by
  have hv := div_pos_iff.mpr (mul_pos_iff.mp h)
  have hr : -(V C.v m / V C.v p * Real.exp (C.beta*Real.log (V C.v p))) < 0 :=
    neg_neg_of_pos (mul_pos hv (Real.exp_pos _))
  rw [divergence (right_ne_zero_of_mul h.ne')]
  exact ⟨mul_nonneg_of_nonpos_of_nonpos hr.le (C.sign _),
    fun hp => mul_pos_of_neg_of_neg hr (C.strict (p,1) hp)⟩

theorem positive (h : 0 < V C.v m * V C.v p) (hp : p.2 ≠ 0) :
    0 < Flux.mean (force f C.beta C.v m) m (p-m) := by
  apply intervalIntegral.integral_pos zero_lt_one (smooth_segment h).div
  · intro s hs
    exact mul_nonneg hs.1.le (C.nonneg (ray_side h ⟨hs.1.le,hs.2⟩)).1
  · refine ⟨1,⟨zero_le_one,le_rfl⟩,?_⟩
    simpa [Flux.ray] using (C.nonneg h).2 hp

def value (e : ℝ) (m z : Plane) := e * Flux.flux (force f C.beta C.v m) m (z-m)

theorem cont {e : ℝ} (h : 0 < V C.v m * V C.v p) : ContinuousAt (C.value e m) p :=
  continuousAt_const.mul ((smooth_segment h).cont.comp (f:=fun z : Plane => z-m)
    (continuousAt_id.sub continuousAt_const))

theorem positive_or_zero (h : 0 < V C.v m * V C.v p) :
    0 ≤ Flux.mean (force f C.beta C.v m) m (p-m) := by
  apply intervalIntegral.integral_nonneg zero_le_one
  intro s hs
  exact mul_nonneg hs.1 (C.nonneg (ray_side h hs)).1

theorem growing {a : ℝ} (h : Trajectory f z) (hw : ∀ t, 0 < (z t).2)
    (hs : ∀ t, 0 < V C.v m * V C.v (affine (z t)))
    (ha : ∀ t, 0 < a * wedge (affine (z t)-m) (vel f (affine (z t)))) :
    StrictMono ((C.value a m ∘ affine) ∘ z) := by
  let d := fun t => a * wedge (affine (z t)-m) ((z t).2 • vel f (affine (z t)))
  have hp (t) : 0 < d t := by
    convert mul_pos (hw t) (ha t) using 1
    simp only [d,wedge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  let k := fun t => Flux.mean (force f C.beta C.v m) m (affine (z t)-m)
  have hd (t) : HasDerivAt ((C.value a m ∘ affine) ∘ z) (d t*k t) t := by
    have hpar : wedge ((z t).2 • vel f (affine (z t))) (force f C.beta C.v m (affine (z t))) = 0 := by
      simp [force,wedge]; ring
    have he := (Flux.rate (h.affine_rate (hw t).ne') (smooth_segment (hs t)) hpar).const_mul a
    exact he.congr_deriv (by simp only [comp_apply,d,k,mul_assoc])
  refine C.strict_on h (fun t => (hd t).differentiableAt) (fun t => ?_) (fun t ht => ?_)
  · rw [(hd t).deriv]; exact mul_nonneg (hp t).le (C.positive_or_zero (hs t))
  · rw [(hd t).deriv]; exact mul_pos (hp t) (C.positive (hs t) (div_ne_zero ht (hw t).ne'))

include C

theorem no_orbit (h : ClosedOrbit f z T) : False := by
  obtain ⟨m,hv,_,hm,_⟩ := h.encloses
  obtain ⟨x,hx,hn,⟨P,hP,ht⟩,he⟩ := h.projects
  let L : FourCycles.Loop (field f) := ⟨x,hx,hn,P,hP,ht⟩
  obtain ⟨B,hB⟩ := FourCycles.radial_frame (field f)
  let a := (field f).Y.dx m
  apply h.no_increase (C.value a m ∘ affine)
  apply C.growing h.toTrajectory h.interior (C.periodic_mark h hm)
  intro t
  have h' : affine (z t) ∈ range L.z := he.symm ▸ mem_range_self t
  have hr := B.chords_angular hB L (he.symm ▸ hm) ((field_eval _ _).trans hv)
    (B.orbit_subset_chords L h') (fun eq => hm.1 (eq ▸ mem_range_self t))
  simpa only [FourCycles.Field.angular,field_eval] using hr

theorem uncut_side (h : N.Uncut m) {a : Space} (ha : a ∈ N.support) :
    0 < V C.v m * cut C.v a := by
  obtain ⟨x,hx,he⟩ := (N.uncut_iff m).mp h (-C.v.2,C.v.1)
  have he' : cut C.v x = x.2 * V C.v m := by
    simp only [Network.line,Affine.wedge,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul] at he
    unfold cut V along
    linear_combination -he
  have ht := C.network_side hx ha
  rw [he',mul_assoc] at ht
  exact pos_of_mul_pos_right ht (N.disk_mem hx).2

def separates : Prop := ∀ p q, vel f p = 0 → vel f q = 0 → tr f p = 0 → tr f q = 0 →
  0 < V C.v p * V C.v q → q = p

theorem pivot (hi : ¬badInfinity f) (hs : SimpleZeros f) (hu : C.separates)
    (hn : N.Interior) : ∃ p, N.Pivot p := by
  apply N.pivot_of_unique hi hs
  intro p q hp hq hd he ha hb
  by_contra! hne
  obtain ⟨h₁,h₂⟩ := Network.double_interior hn hi hs hp hq hd he ha hb hne
  obtain ⟨a,ha'⟩ := N.inhabit
  have hv := mul_pos (C.uncut_side ha (N.knot_mem ha')) (C.uncut_side hb (N.knot_mem ha'))
  rw [mul_mul_mul_comm] at hv
  exact hne (hu p q hp hq h₁ h₂ (pos_of_mul_pos_left hv (mul_self_nonneg _)))

theorem no_interior (hi : ¬badInfinity f) (hs : SimpleZeros f) (hu : C.separates)
    (hn : N.Interior) : False := by
  obtain ⟨m,h⟩ := C.pivot hi hs hu hn
  apply N.strict_no (C.value (Network.sense f m) m ∘ affine)
  · intro q hq
    have he := N.knot_mem hq
    exact (C.cont (C.network_mark h hn he)).comp (Ridge.affine_cont (hn _ he))
  intro a b y e
  have hw := fun t => hn _ (N.track_mem e t)
  exact C.growing e.orbit hw (fun t => C.network_mark h hn (N.track_mem e t))
    (fun t => h.affine_angular e t (hw t))

theorem pole (h : saddle f (p,0)) (hb : -3 ≤ C.beta) : cut C.v (p,0) * turn f p < 0 := by
  obtain ⟨hs,hn,_,ht⟩ := Equator.data h
  have h₁ : Angle.along C.v (hom f p 0) = radial f (p,0)*cut C.v (p,0) := by
    have hh := cross_rate f (p,0) C.v
    rw [h.2.1,show cut C.v 0 = 0 by simp [cut,Angle.along]] at hh
    linarith
  have h₂ : phi f C.beta C.v (p,0) ≤ 0 := C.sign _
  rw [phi,trace_boundary _ _ hs,h₁] at h₂
  have he : cut C.v (p,0) * (turn f p + (3+C.beta) * radial f (p,0)) ≤ 0 := by
    linarith
  have hne := C.free (p,0) h
  have hb' : 0 ≤ 3+C.beta := by linarith
  rcases mul_pos_iff.mp ht with ⟨hp,hr⟩|⟨hp,hr⟩
  · apply mul_neg_of_neg_of_pos _ hp
    exact lt_of_le_of_ne (nonpos_of_mul_nonpos_left he
      (add_pos_of_pos_of_nonneg hp (mul_nonneg hb' hr.le))) hne
  · apply mul_neg_of_pos_of_neg _ hp
    exact lt_of_le_of_ne (nonneg_of_mul_nonpos_left he
      (add_neg_of_neg_of_nonpos hp (mul_nonpos_of_nonneg_of_nonpos hb' hr.le))) hne.symm

theorem inside (hb : -3 ≤ C.beta) : N.Interior := by
  have h : N.Sided Prod.snd := by
    apply N.height.sided
    rintro ⟨p,u⟩ ⟨q,v⟩ z e hz
    have hu : u = 0 := tendsto_nhds_unique ((continuous_snd.tendsto _).comp e.start)
      (tendsto_const_nhds.congr' (Eventually.of_forall (fun t => (hz t).symm)))
    have hv : v = 0 := tendsto_nhds_unique ((continuous_snd.tendsto _).comp e.stop)
      (tendsto_const_nhds.congr' (Eventually.of_forall (fun t => (hz t).symm)))
    subst u; subst v
    obtain ⟨hp,hq⟩ := boundary_turn e hz
    have h₁ := neg_of_mul_neg_left (C.pole (N.isSaddle e.left) hb) hp.le
    have h₂ := pos_of_mul_neg_left (C.pole (N.isSaddle e.right) hb) hq.le
    have he := C.network_side (N.knot_mem e.left) (N.knot_mem e.right)
    exact he.not_ge (mul_neg_of_neg_of_pos h₁ h₂).le
  rcases h with h|h
  · exact h
  obtain ⟨p,hp⟩ := N.inhabit
  exact ((h _ (N.knot_mem hp)).not_ge (N.isSaddle hp).1.2).elim

theorem no_circuit (hi : ¬badInfinity f) (hs : SimpleZeros f) (hu : C.separates)
    (hb : leadingTag f ≠ 2 ∨ -3 ≤ C.beta) : ¬circuit f := by
  intro e
  obtain ⟨N⟩ := network_of_circuit e
  exact C.no_interior hi hs hu (hb.elim (N.interior hi) C.inside)

end Chambers.Dulac.SplitCut
