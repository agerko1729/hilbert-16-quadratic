import Height261
import FourCycles.PositiveRay

/-! A trajectory with angular speed bounded away from zero visits
both half-planes on every sufficiently long time interval. -/
open Filter Set Function
open scoped Topology
noncomputable section
namespace Chambers.Angle
open FourCycles (wedge)
open Local (square square_pos)

def along (v q : Plane) := v.1*q.1 + v.2*q.2
def theta (v q : Plane) := Real.arctan (-along v q / wedge v q)

theorem d_along (v : Plane) {t : ℝ} {u : Plane} {z : ℝ → Plane} (h : HasDerivAt z u t) :
    HasDerivAt (along v ∘ z) (along v u) t :=
  ((show HasDerivAt (fun s => (z s).1) u.1 t from h.fst).const_mul _).add ((show HasDerivAt (fun s => (z s).2) u.2 t from h.snd).const_mul _)

theorem d_wedge (v : Plane) {t : ℝ} {u : Plane} {z : ℝ → Plane} (h : HasDerivAt z u t) :
    HasDerivAt (wedge v ∘ z) (wedge v u) t :=
  ((show HasDerivAt (fun s => (z s).2) u.2 t from h.snd).const_mul _).sub ((show HasDerivAt (fun s => (z s).1) u.1 t from h.fst).const_mul _)

theorem d_theta {v u : Plane} {t : ℝ} {z : ℝ → Plane} (h : HasDerivAt z u t)
    (hw : wedge v (z t) ≠ 0) :
    HasDerivAt (theta v ∘ z) (wedge (z t) u / square (z t)) t := by
  have hn : z t ≠ 0 := by intro e; simp [e,wedge] at hw
  have hp := square_pos hn
  have hd := (((d_along v h).neg).div (d_wedge v h) hw).arctan
  convert! hd using 1
  simp only [Pi.neg_apply,comp_apply,Pi.div_apply]
  field_simp
  unfold wedge along square
  ring

theorem transverse {v u q : Plane} (hv : v ≠ 0) (he : wedge v q = 0)
    (h : wedge q u ≠ 0) : wedge v u ≠ 0 := by
  intro hh
  have he' : square v * wedge q u = 0 := by
    unfold square wedge at *
    linear_combination (v.1*q.1 + v.2*q.2)*hh - (v.1*u.1+v.2*u.2)*he
  exact mul_ne_zero (square_pos hv).ne' h he'

theorem bound (v p q : Plane) : |theta v p - theta v q| < Real.pi := by
  have h := Real.arctan_mem_Ioo (-along v p / wedge v p)
  have h' := Real.arctan_mem_Ioo (-along v q / wedge v q)
  rw [abs_lt]
  unfold theta
  constructor <;> linarith [h.1,h.2,h'.1,h'.2]

theorem hits {v : Plane} (hv : v ≠ 0) {z D : ℝ → Plane} {C a b : ℝ} (hC : 0 < C)
    (hd : Real.pi/C < b-a) (hz : ∀ t ∈ Ioo a b, HasDerivAt z (D t) t)
    (hr : ∀ t ∈ Ioo a b, C ≤ |wedge (z t) (D t) / square (z t)|) :
    (∃ t ∈ Ioo a b, 0 < wedge v (z t)) ∧ ∃ t ∈ Ioo a b, wedge v (z t) < 0 := by
  have hpi := div_pos Real.pi_pos hC
  have he : ∃ t ∈ Ioo a b, wedge v (z t) = 0 := by
    by_contra! hn
    let x := (a+b-Real.pi/C)/2
    have hax : a < x := by unfold x; linarith
    have hbx : x+Real.pi/C < b := by unfold x; linarith
    have hs : Icc x (x+Real.pi/C) ⊆ Ioo a b :=
      fun _ h => ⟨hax.trans_le h.1,h.2.trans_lt hbx⟩
    have hder (t) (ht : t ∈ Icc x (x+Real.pi/C)) := d_theta (hz t (hs ht)) (hn t (hs ht))
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (theta v ∘ z)
      (fun t => wedge (z t) (D t) / square (z t)) (lt_add_of_pos_right x hpi)
      (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
      (fun t ht => hder t (Ioo_subset_Icc_self ht))
    have hh := hr t (hs (Ioo_subset_Icc_self ht))
    rw [he,add_sub_cancel_left,abs_div,abs_of_pos hpi,le_div_iff₀ hpi,mul_div_cancel₀ _ hC.ne'] at hh
    exact (bound _ _ _).not_ge hh
  obtain ⟨t,ht,he⟩ := he
  have hn := transverse hv he (show wedge (z t) (D t) ≠ 0 from fun hh => by
    have hp := hC.trans_le (hr t ht)
    rw [hh,zero_div,abs_zero] at hp
    exact lt_irrefl _ hp)
  have hder := d_wedge v (hz t ht)
  constructor
  · by_contra! hh
    have hmax : IsLocalMax (wedge v ∘ z) t := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
      exact (hh r hr).trans he.ge
    exact hn (hmax.hasDerivAt_eq_zero hder)
  · by_contra! hh
    have hmin : IsLocalMin (wedge v ∘ z) t := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
      exact he.le.trans (hh r hr)
    exact hn (hmin.hasDerivAt_eq_zero hder)

end Chambers.Angle
