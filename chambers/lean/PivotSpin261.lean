import Pivot261

/-! The angular speed and the normalized degree-eight polynomial
satisfy the two-observer criterion on a marked circuit. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sense
open Chambers.Affine
local notation "R" => Chambers.Affine.sq

def α (f : Coeff) (p : Plane) (q : Space) :=
  Collar.dot (vector p q) (hom f q.1 q.2) / R (vector p q)
def β (f : Coeff) (p : Plane) (q : Space) := speed f p q / R (vector p q)

variable {f : Coeff} {p : Plane} {q : Space} {z : ℝ → Space} {t : ℝ}

theorem radial_form (hv : vel f p = 0) (hn : vector p q ≠ 0) :
    hom f q.1 q.2 = α f p q • vector p q + β f p q • perp (vector p q) := by
  unfold α β
  rw [←wedge_speed hv]
  exact split hn _

theorem orbit (e : Trajectory f z) (hv : vel f p = 0) (hn : vector p (z t) ≠ 0) :
    HasDerivAt (vector p ∘ z) ((α f p (z t)-radial f (z t)) • vector p (z t) +
      β f p (z t) • perp (vector p (z t))) t := by
  have he : HasDerivAt (vector p ∘ z)
      (hom f (z t).1 (z t).2-radial f (z t) • vector p (z t)) t := by
    exact (((e.X t).sub ((e.W t).mul_const p.1)).prodMk
      ((e.Y t).sub ((e.W t).mul_const p.2))).congr_deriv (by
        ext <;> simp [compact,vector] <;> ring)
  rw [radial_form hv hn] at he
  exact he.congr_deriv (by rw [sub_smul]; abel)

theorem observer (e : Trajectory f z) (hv : vel f p = 0) (hn : vector p (z t) ≠ 0) (s : ℝ) :
    HasDerivAt (fun t => s*normE f p (vector p (z t)))
      ((s*speed f p (z t)) * E' f p (vector p (z t)) / (R (vector p (z t)))^5) t := by
  have he := normalized (f:=f) (p:=p) (u:=vector p ∘ z) (orbit e hv hn) hn
  exact (he.const_mul s).congr_deriv (by
    simp only [Function.comp_apply,β]
    field_simp [(sq_pos hn).ne'])

theorem stopped_sign (e : Trajectory f z) (hv : vel f p = 0)
    (hn : vector p (z t) ≠ 0) (hh : K f p (vector p (z t)) ≠ 0)
    (he : speed f p (z t) = 0) :
    0 < deriv (speed f p ∘ z) t * normE f p (vector p (z t)) := by
  let q := z t
  let v := vector p q
  have hw : 0 < q.2 := by
    refine (e.mem t).2.lt_of_ne ?_
    intro hh
    have hk := (e.boundary_rate t hh.symm).2
    have he' : ang f (z t).1 = 0 := by simpa [speed,vector,←hh] using he
    rw [he'] at hk; norm_num at hk
  have hb : β f p (z t) = 0 := by simp [β,he]
  have ha : ang f v = -(q.2 * K f p v) := eq_neg_of_add_eq_zero_right he
  have hr : hom f q.1 q.2 = α f p q • v := by
    simpa only [hb,zero_smul,add_zero] using radial_form hv hn
  have hr' : α f p q ≠ 0 := by
    intro h
    rw [h,zero_smul,hom_affine hw.ne'] at hr
    exact e.affine_moving hw.ne' ((smul_eq_zero.mp hr).resolve_left (pow_ne_zero _ hw.ne'))
  have hd : D f p v = -α f p q*K f p v := by
    have hq : Q f v = α f p q • v - q.2 • L f p v := by
      rw [homogeneous hv] at hr
      exact eq_sub_of_add_eq' hr
    unfold D K
    rw [hq]
    simp [wedge]; ring
  have hD : D f p v ≠ 0 := hd.trans_ne (mul_ne_zero (neg_ne_zero.mpr hr') hh)
  have ho := orbit e hv hn
  have hk := krate (f:=f) (p:=p) (u:=vector p ∘ z) ho
  have hu := arate (f:=f) (u:=vector p ∘ z) ho
  have hrate : HasDerivAt (speed f p ∘ z) (q.2 * D f p v) t := by
    apply (((e.W t).mul hk).add hu).congr_deriv
    simp only [Function.comp_apply,compact,hb,zero_mul,add_zero]
    change (-radial f q * q.2)*K f p v+q.2*(2*(α f p q-radial f q)*K f p v)
      +3*(α f p q-radial f q)*ang f v = _
    rw [ha,hd]
    ring
  rw [hrate.deriv]
  change 0 < q.2*D f p v*normE f p v
  have hform : q.2*D f p v*normE f p v =
      (q.2 * K f p v * D f p v)^2 / (R v)^4 := by
    unfold normE E
    rw [ha]
    ring
  rw [hform]
  exact div_pos (sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero hw.ne' hh) hD))
    (pow_pos (sq_pos hn) _)

end Chambers.Sense