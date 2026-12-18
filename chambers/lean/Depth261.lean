import Collar261

/-! Recurrent trajectories avoid the interior of the Lyapunov collar. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Collar

variable {f : Coeff} {p : Plane}

def depth (f : Coeff) (p q : Plane) := max 0 (radius f p - energy f p (q-p))

theorem continuous_depth (f : Coeff) (p : Plane) : Continuous (depth f p) := by
  unfold depth energy metric Affine.act dot
  fun_prop

theorem exceeds (hv : vel f p = 0) (hd : 0 < det f p) {q : Plane}
    (h : vel f q = 0) (hn : q ≠ p) : radius f p < energy f p (q-p) := by
  by_contra! he
  have hh := essential hv hd (sub_ne_zero.mpr hn) he
  rw [show p+(q-p) = q by abel,h] at hh
  simp [metric,dot,Affine.act_zero] at hh

theorem avoid (hv : vel f p = 0) (hd : 0 < det f p) {q : ℝ → Plane} {m : ℝ → ℝ}
    (hm : ∀ t, m t ≠ 0) (hn : ∀ t, q t ≠ p)
    (hr : ∀ t, HasDerivAt q (m t • vel f (q t)) t)
    (he : Barrier.Ends (depth f p ∘ q)) (t : ℝ) :
    radius f p ≤ energy f p (q t-p) := by
  by_contra! ht
  have hc : Continuous q := continuous_iff_continuousAt.mpr fun t => (hr t).continuousAt
  obtain ⟨s,hs,hh⟩ := Barrier.positive_max he ((continuous_depth _ _).comp hc)
    ((sub_pos.mpr ht).trans_le (le_max_right _ _))
  have hp : 0 < radius f p - energy f p (q s-p) :=
    (lt_max_iff.mp hh).resolve_left (lt_irrefl _)
  have hl : IsLocalMax (fun t => radius f p-energy f p (q t-p)) s := by
    filter_upwards [hs] with t h
    exact (le_max_right _ _).trans (h.trans_eq (max_eq_right hp.le))
  have hz := hl.hasDerivAt_eq_zero ((energy_rate (p:=p) (hr s)).const_sub (radius f p))
  have hw := essential hv hd (sub_ne_zero.mpr (hn s)) (sub_pos.mp hp).le
  rw [show p+(q s-p) = q s by abel] at hw
  exact (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) (hm s)) hw)) hz

end Chambers.Collar

namespace Chambers
variable {f : Coeff} {p : Plane}

theorem ClosedOrbit.outer {T : ℝ} {z : ℝ → Space} (e : ClosedOrbit f z T)
    (hv : vel f p = 0) (hd : 0 < det f p) (t : ℝ) :
    Collar.radius f p ≤ Collar.energy f p (affine (z t)-p) := by
  refine Collar.avoid hv hd (q := affine ∘ z) (fun t => (e.interior t).ne') ?_
    (fun t => e.toTrajectory.affine_rate (e.interior t).ne') ?_ t
  · intro s he
    change affine (z s) = p at he
    exact e.toTrajectory.affine_moving (e.interior s).ne' (he ▸ hv)
  left
  exact ⟨T,e.pos,fun t => by simp only [Function.comp_apply,e.periodic t]⟩

theorem Network.Chart.outer {g : Coeff} {N : Network f} {G : Space → Plane} (C : N.Chart g G)
    (hv : vel g p = 0) (hd : 0 < det g p) {q : Space} (hq : q ∈ N.support) :
    Collar.radius g p ≤ Collar.energy g p (G q-p) := by
  have hn {a : Space} (ha : a ∈ N.knots) : Collar.radius g p < Collar.energy g p (G a-p) :=
    Collar.exceeds hv hd (C.knot _ ha).1 (C.avoids hv hd.le (N.knot_mem ha))
  rcases hq with hq|⟨a,b,z,e,t,rfl⟩
  · exact (hn hq).le
  refine Collar.avoid hv hd (q := G ∘ z) (fun s => (C.pos _ (N.track_mem e s)).ne')
    (fun s => C.avoids hv hd.le (N.track_mem e s)) (C.ode _ _ _ e) ?_ t
  have he {a : Space} (ha : a ∈ N.knots) : Collar.depth g p (G a) = 0 :=
    max_eq_left (sub_nonpos.mpr (hn ha).le)
  have hc := Collar.continuous_depth g p
  have hl := hc.continuousAt.tendsto.comp ((C.cont _ (N.knot_mem e.left)).tendsto.comp e.start)
  have hr := hc.continuousAt.tendsto.comp ((C.cont _ (N.knot_mem e.right)).tendsto.comp e.stop)
  rw [he e.left] at hl
  rw [he e.right] at hr
  exact .inr ⟨hl,hr⟩

end Chambers