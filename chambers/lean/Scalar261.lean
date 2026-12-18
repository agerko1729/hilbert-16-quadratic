import Network261
import Barriers261

/-! An extremum criterion for an angular coordinate on a circuit. A
strictly positive crossing derivative is required only at zeros of the
scalar polynomial reachable between two values on the circuit. -/
noncomputable section
open Filter Set
open scoped Topology
namespace Chambers.Network

variable {f : Coeff} (N : Network f) {L : Space → ℝ}

theorem Sided.ne {N : Network f} (h : N.Sided L) {p : Space} (hp : p ∈ N.support) :
    L p ≠ 0 := by
  rcases h with h|h
  · exact (h p hp).ne'
  exact (h p hp).ne

theorem Sided.scale {N : Network f} (h : N.Sided L) :
    ∃ s : ℝ, s^2 = 1 ∧ ∀ p ∈ N.support, 0 < s*L p := by
  rcases h with h|h
  · exact ⟨1,by norm_num,fun p hp => by simpa using h _ hp⟩
  exact ⟨-1,by norm_num,fun p hp => by simpa using h _ hp⟩

structure Scalar (u : Space → ℝ) (D : ℝ → ℝ) : Prop where
  smooth : Differentiable ℝ D
  limit : ∀ p ∈ N.knots, ContinuousAt u p
  knot : ∀ p ∈ N.knots, D (u p) = 0
  separate : ∀ r, D r = 0 → deriv D r ≤ 0 → N.Sided (fun p => u p - r)
  diff : ∀ a b z, N.Track a b z → Differentiable ℝ (u ∘ z)
  mobile : ∀ a b z, N.Track a b z → ∃ t, u (z t) ≠ u a
  second : ∀ a b z, N.Track a b z → ∀ t, deriv (u ∘ z) t = 0 →
    ∃ k > 0, HasDerivAt (deriv (u ∘ z)) (k*D (u (z t))) t

namespace Scalar
variable {N} {u : Space → ℝ} {D : ℝ → ℝ} (h : N.Scalar u D)
include h

theorem sign {x y : Space} (hx : x ∈ N.support) (hy : y ∈ N.support)
    (hlt : u x < u y) (hw : 0 ≤ D (u x)) : 0 < D (u y) := by
  apply FourCycles.Excursion.upcross hlt (fun t _ => h.smooth t) _ hw
  intro r hr hz
  by_contra! he
  rcases h.separate r hz he with hv|hv
  · exact hr.1.not_gt (sub_pos.mp (hv x hx))
  exact hr.2.not_gt (sub_neg.mp (hv y hy))

private theorem accel {a b : Space} {z : ℝ → Space} (e : N.Track a b z) (s t : ℝ)
    (hs : s ≠ 0) (hm : IsLocalMax (fun x => s*(u (z x)-u a)) t) :
    s * D (u (z t)) ≤ 0 := by
  let w := fun x => s*(u (z x)-u a)
  have hd (x : ℝ) : HasDerivAt w (s*deriv (u ∘ z) x) x :=
    (((h.diff _ _ _ e x).hasDerivAt.sub_const _).const_mul s)
  have hn : deriv (u ∘ z) t = 0 :=
    (mul_eq_zero.mp (hm.hasDerivAt_eq_zero (hd t))).resolve_left hs
  obtain ⟨k,hk,hh⟩ := h.second _ _ _ e t hn
  have hder : deriv w = fun x => s*deriv (u ∘ z) x := funext fun x => (hd x).deriv
  have hh' : HasDerivAt (deriv w) (s*(k*D (u (z t)))) t := by
    rw [hder]; exact hh.const_mul s
  have hv : deriv (deriv w) t ≤ 0 := Barrier.second_nonpos hm (hd t).continuousAt
  rw [hh'.deriv,mul_left_comm] at hv
  exact nonpos_of_mul_nonpos_right hv hk

theorem impossible : False := by
  obtain ⟨a,ha⟩ := N.inhabit
  obtain ⟨b,z,e⟩ := N.leaves ha
  have h₁ := h.knot a ha
  have h₂ := h.knot b e.right
  have ha' := N.knot_mem ha
  have hb' := N.knot_mem e.right
  have he : u b = u a := by
    rcases lt_trichotomy (u b) (u a) with hv|hv|hv
    · exact (h₁.le.not_gt (h.sign hb' ha' hv h₂.ge)).elim
    · exact hv
    exact (h₂.le.not_gt (h.sign ha' hb' hv h₁.ge)).elim
  obtain ⟨t,ht⟩ := h.mobile _ _ _ e
  let s := u (z t)-u a
  have hn : s ≠ 0 := sub_ne_zero.mpr ht
  let w := fun x => s*(u (z x)-u a)
  have hp : 0 < w t := mul_self_pos.mpr hn
  have hc : Continuous w := continuous_const.mul ((h.diff _ _ _ e).continuous.sub continuous_const)
  have hEnd : Barrier.Ends w := by
    right
    have hl := ((((h.limit _ ha).tendsto.comp e.start).sub_const (u a)).const_mul s)
    have hr := ((((h.limit _ e.right).tendsto.comp e.stop).sub_const (u a)).const_mul s)
    rw [he,sub_self,mul_zero] at hr
    rw [sub_self,mul_zero] at hl
    exact ⟨hl,hr⟩
  obtain ⟨x,hm,hh⟩ := Barrier.positive_max hEnd hc hp
  have hv := h.accel e s x hn hm
  have hx := N.track_mem e x
  rcases mul_pos_iff.mp hh with ⟨hs,hr⟩|⟨hs,hr⟩
  · exact hv.not_gt (mul_pos hs (h.sign ha' hx (sub_pos.mp hr) h₁.ge))
  have hm' : 0 ≤ D (u (z x)) := by
    by_contra! he
    exact hv.not_gt (mul_pos_of_neg_of_neg hs he)
  exact h₁.le.not_gt (h.sign hx ha' (sub_neg.mp hr) hm')

end Scalar
end Chambers.Network