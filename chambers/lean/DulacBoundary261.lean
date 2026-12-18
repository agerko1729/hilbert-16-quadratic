import DulacCut261
import AngularRates261

/-! For exponents at least -3, angular stability at a boundary
saddle fixes the side of the linear cut. Adjacent boundary saddles
of a network would have to occupy opposite sides. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Dulac
variable {f : Coeff} {N : Network f} {z : ℝ → Space} {p q : Plane}

theorem boundary_turn (e : N.Track (p,0) (q,0) z) (hb : ∀ t, (z t).2 = 0) :
    0 < turn f p ∧ turn f q < 0 := by
  let u := fun t => (z t).1
  have hod (t : ℝ) : HasDerivAt u ((0:ℝ) • u t + ang f (u t) • Affine.perp (u t)) t := by
    have he : z t = (u t,0) := Prod.ext rfl (hb t)
    have hh := e.orbit.mem t
    rw [he] at hh
    have hs : (u t).1^2+(u t).2^2=1 := by simpa using hh.1
    have ha : HasDerivAt u (compact f (z t)).1 t := (e.orbit.ode t).fst
    rw [he,boundary_vector hs] at ha
    convert! ha using 1
    ext <;> simp [Affine.perp] <;> ring
  have hd (t) : HasDerivAt (ang f ∘ u) ((turn f ∘ u) t * (ang f ∘ u) t) t := by
    simpa [mul_comm] using Sense.arate (f:=f) (hod t)
  have hmem (t) : (ang f ∘ u) t ≠ 0 := by
    have h := (e.orbit.boundary_rate t (hb t)).2
    exact fun hh => h.ne' (by rw [show ang f (z t).1 = 0 from hh]; norm_num)
  obtain ⟨_,_,hp,hpp⟩ := Equator.data (N.isSaddle e.left)
  obtain ⟨_,_,hq,hqq⟩ := Equator.data (N.isSaddle e.right)
  have hc : Continuous (ang f) := by unfold ang hom; fun_prop
  have ht : Continuous (turn f) := by unfold turn; fun_prop
  have hl : Tendsto u atBot (𝓝 p) := (continuous_fst.tendsto _).comp e.start
  have hr : Tendsto u atTop (𝓝 q) := (continuous_fst.tendsto _).comp e.stop
  have h₁ := Barrier.goes_left hd (hp ▸ (hc.tendsto _).comp hl) ((ht.tendsto _).comp hl) hmem
  have h₂ := Barrier.goes_right hd (hq ▸ (hc.tendsto _).comp hr) ((ht.tendsto _).comp hr) hmem
  exact ⟨h₁.lt_of_ne (left_ne_zero_of_mul hpp.ne').symm,h₂.lt_of_ne (left_ne_zero_of_mul hqq.ne')⟩

theorem trace_boundary (f : Coeff) (p : Plane) (h : Affine.sq p = 1) :
    tau f (p,0) = turn f p + 3*radial f (p,0) := by
  have he : tau f (p,0) * Affine.sq p = turn f p + 3*radial f (p,0) := by
    simp only [tau,turn,radial,hom,Affine.sq]
    ring
  rwa [h,mul_one] at he

namespace Certificate
variable (C : Certificate f)

theorem pole (h : saddle f (p,0)) (hb : -3 ≤ C.beta) : cut C.v (p,0) * turn f p < 0 := by
  obtain ⟨hs,hn,_,ht⟩ := Equator.data h
  have h₁ : Angle.along C.v (hom f p 0) = radial f (p,0)*cut C.v (p,0) := by
    have hh := cross_rate f (p,0) C.v
    rw [h.2.1,show cut C.v 0 = 0 by simp [cut,Angle.along]] at hh
    linarith
  have h₂ := C.strict (p,0) hn
  rw [phi,trace_boundary _ _ hs,h₁] at h₂
  have he : cut C.v (p,0) * (turn f p + (3+C.beta) * radial f (p,0)) < 0 := by
    linarith
  have hb' : 0 ≤ 3+C.beta := by linarith
  rcases mul_pos_iff.mp ht with ⟨hp,hr⟩|⟨hp,hr⟩
  · have hh := (add_pos_of_pos_of_nonneg hp (mul_nonneg hb' hr.le)).le
    exact mul_neg_of_neg_of_pos (neg_of_mul_neg_left he hh) hp
  · have hh := (add_neg_of_neg_of_nonpos hp (mul_nonpos_of_nonneg_of_nonpos hb' hr.le)).le
    exact mul_neg_of_pos_of_neg (pos_of_mul_neg_left he hh) hp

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

include C

theorem trace_ne {x : Plane} (hx : x ≠ 0) (hv : vel f x = 0) : tr f x ≠ 0 := by
  intro he
  have h := C.strict (x,1) hx
  simp [affine_phi,hv,he,Angle.along] at h

theorem unique : Network.WeakUnique f := by
  have zero (x : Plane) (hv : vel f x = 0) (he : tr f x = 0) : x = 0 := by
    by_contra hn
    exact C.trace_ne hn hv he
  intro x hx y hy
  exact (zero x hx.1 hx.2.2).trans (zero y hy.1 hy.2.2).symm

theorem no_circuit (hi : ¬badInfinity f) (hs : SimpleZeros f) (h : leadingTag f ≠ 2 ∨ -3 ≤ C.beta) :
    ¬circuit f := by
  intro e
  obtain ⟨N⟩ := network_of_circuit e
  exact C.no_interior hi hs C.unique (h.elim (N.interior hi) C.inside)

end Certificate
end Chambers.Dulac
