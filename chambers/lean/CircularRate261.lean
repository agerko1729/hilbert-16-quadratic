import Circles261

/-! An auxiliary scalar equation yields a strict monotone function
on every interior trajectory off the invariant circle. It also
controls the transverse multiplier on the circle itself. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Circles
variable {s : ℝ} {z : ℝ → Space} {q : ℝ → ℝ} {T : ℝ}

def rate (s : ℝ) (p : Space) := 8*p.1.1 - 2*radial (sys s) p

def Scalar (s : ℝ) (z : ℝ → Space) (q : ℝ → ℝ) :=
  ∀ t, HasDerivAt q (rate s (z t) * q t) t

theorem geom (hz : Trajectory (sys s) z) : Scalar s z (G ∘ z) := by
  intro t
  have h := (((hz.X t).pow 2).add ((hz.Y t).pow 2)).sub ((hz.W t).pow 2)
  convert h using 1 <;> try rfl
  rw [compact,formula]
  simp only [rate,G,comp_apply,Nat.reduceSub,Nat.cast_ofNat,pow_one]
  ring

theorem H_deriv (hz : Trajectory (sys s) z) (t : ℝ) :
    HasDerivAt (H s ∘ z)
      ((8*s*(z t).1.1-radial (sys s) (z t))*H s (z t) + 32*s*(z t).1.1^2) t := by
  have h := ((hz.W t).const_mul (15+2*s)).add ((hz.Y t).const_mul (8*s))
  convert h using 1 <;> try rfl
  rw [compact,formula]
  unfold B H
  ring

theorem Scalar.constant (hq : Scalar s z q) (hz : Trajectory (sys s) z) (t : ℝ) :
    q t = q 0 * Real.exp (duration (rate s ∘ z) t) := by
  have hr : Continuous (rate s) := by unfold rate radial hom; fun_prop
  let e := fun t => Real.exp (duration (rate s ∘ z) t)
  have hp (t) : 0 < e t := Real.exp_pos _
  have hd (t) : HasDerivAt (fun t => q t / e t) 0 t := by
    have hh := (hq t).div (duration_deriv (hr.comp hz.cont) t).exp (hp t).ne'
    convert hh using 1
    simp only [comp_apply]
    ring
  have he := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) t 0
  have he' : q t / e t = q 0 := by simpa [e,duration] using he
  exact (div_eq_iff (hp t).ne').1 he'

theorem axis_ne (hz : Trajectory (sys s) z) (t : ℝ) (hx : (z t).1.1 = 0) :
    (compact (sys s) (z t)).1.1 ≠ 0 := by
  intro h
  apply hz.moving t
  apply Prod.ext
  · refine Prod.ext h ?_
    simp [compact,formula,radial_eq,hx]
  · simp [compact,radial_eq,hx]

theorem strict_rate (hz : Trajectory (sys s) z) {u v : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt u (v t * (z t).1.1^2) t) (hp : ∀ t, 0 < v t) : StrictMono u := by
  have hm := monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv.symm ▸ mul_nonneg (hp t).le (sq_nonneg _))
  intro a b hab
  rcases (hm hab.le).eq_or_lt with he|he
  swap
  · exact he
  have hv (t) (ht : t ∈ Ioo a b) : (z t).1.1 = 0 := by
    have hc : u =ᶠ[𝓝 t] fun _ => u a := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
      exact le_antisymm ((hm hx.2.le).trans_eq he.symm) (hm hx.1.le)
    have hr := (hd t).unique ((hasDerivAt_const t (u a)).congr_of_eventuallyEq hc)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hr).resolve_left (hp t).ne')
  obtain ⟨t,ha,hb⟩ := exists_between hab
  have hc : (fun t => (z t).1.1) =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo a b from ⟨ha,hb⟩)] with x hx
    exact hv _ hx
  have hr := (hz.X t).unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq hc)
  exact (axis_ne hz t (hv _ ⟨ha,hb⟩) hr).elim

def test (s : ℝ) (z : Space) (q : ℝ) :=
  if s=1 then H s z*z.2/q else -(H s z*q) / z.2^3

theorem Scalar.increase (hq : Scalar s z q) (hz : Trajectory (sys s) z) (hs : signs s)
    (hn : q 0 ≠ 0) (hw : ∀ t, 0 < (z t).2) :
    StrictMono (fun t => q 0 * test s (z t) (q t)) := by
  have hp (t) : 0 < q 0 * q t := by
    rw [hq.constant hz t,←mul_assoc]
    exact mul_pos (mul_self_pos.mpr hn) (Real.exp_pos _)
  have he (t) : q t ≠ 0 := by intro h; simpa [h] using hp t
  rcases hs with rfl|rfl
  · simp only [test,ite_true]
    apply strict_rate hz (v := fun t => 32 * (z t).2 * (q 0 * q t) / (q t)^2)
    · intro t
      have h := ((((H_deriv hz t).mul (hz.W t)).div (hq t) (he t))).const_mul (q 0)
      convert h using 1 <;> try rfl
      simp only [rate,compact,comp_apply,Pi.mul_apply]
      field_simp
      ring
    · intro t
      exact div_pos (mul_pos (mul_pos (by norm_num) (hw t)) (hp t)) (sq_pos_of_ne_zero (he t))
  · simp only [test,ite_eq_right (show (-1:ℝ) ≠ 1 by norm_num)]
    apply strict_rate hz (v := fun t => 32*(q 0*q t)/(z t).2^3)
    · intro t
      have h := (((H_deriv hz t).mul (hq t)).neg.div ((hz.W t).pow 3)
        (pow_ne_zero _ (hw t).ne')).const_mul (q 0)
      convert h using 1 <;> try rfl
      simp only [rate,compact,comp_apply,Pi.mul_apply,Pi.neg_apply,Pi.pow_apply,
        Nat.reduceSub,Nat.cast_ofNat]
      field_simp
      ring
    · intro t
      exact div_pos (mul_pos (by norm_num) (hp t)) (pow_pos (hw t) _)

theorem Scalar.no_return (hq : Scalar s z q) (hz : ClosedOrbit (sys s) z T) (hs : signs s)
    (he : q T = q 0) : q 0 = 0 := by
  by_contra hn
  have ht := hq.increase hz.toTrajectory hs hn hz.interior hz.pos
  have h : z T = z 0 := by simpa using hz.periodic 0
  simp [he,h] at ht

theorem on_circle (hz : ClosedOrbit (sys s) z T) (hs : signs s) (t : ℝ) : G (z t) = 0 := by
  have hq := geom hz.toTrajectory
  have he := hq.no_return hz hs (congrArg G (by simpa using hz.periodic 0))
  simpa only [he,zero_mul,comp_apply] using hq.constant hz.toTrajectory t

end Chambers.Circles
