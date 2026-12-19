import LagoonDusk261

/-! The signed transverse power extends continuously up to
    the invariant secant, including both saddle corners. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon
variable {d r:ℝ} {z:ℝ→ℝ}
def power (d x:ℝ):ℝ:=(max x 0)^d-(max (-x) 0)^d
theorem power_zero (d:ℝ):power d 0=0:=by simp [power]
theorem power_neg (d x:ℝ):power d (-x)= -power d x:=by simp [power]
theorem power_pos (hd:0<d) (hx:0≤x):power d x=x^d:=by
  rw [power,max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),Real.zero_rpow hd.ne',sub_zero]
theorem power_incr (hd:0<d):StrictMono (power d):=by
  intro x y h
  rcases le_or_gt 0 x with hx|hx
  · rw [power_pos hd hx,power_pos hd (hx.trans h.le)];exact Real.rpow_lt_rpow hx h hd
  have hz:power d x= -(-x)^d:=by rw [←power_pos hd (neg_nonneg.mpr hx.le),power_neg,neg_neg]
  rw [hz]
  rcases le_or_gt 0 y with hy|hy
  · rw [power_pos hd hy];exact (neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr hx) _)).trans_le (Real.rpow_nonneg hy _)
  rw [show power d y= -power d (-y) by rw [power_neg,neg_neg],power_pos hd (neg_nonneg.mpr hy.le)]
  exact neg_lt_neg (Real.rpow_lt_rpow (neg_nonneg.mpr hy.le) (neg_lt_neg h) hd)
theorem power_cont (hd:0<d):Continuous (power d):=by
  unfold power
  have hr:=hd.le
  fun_prop
theorem power_dp (hd:0<d) (h:HasDerivAt z (r*z t) t) (hz:0<z t):
    HasDerivAt (power d ∘ z) (d*r*power d (z t)) t:=by
  have he:power d ∘ z =ᶠ[𝓝 t] (fun x=>z x ^ d):=(h.continuousAt.eventually_const_lt hz).mono fun _ hx=>power_pos hd hx.le
  refine (((Real.hasDerivAt_rpow_const (p:=d) (.inl hz.ne')).comp t h).congr_of_eventuallyEq he).congr_deriv ?_
  rw [power_pos hd hz.le,Real.rpow_sub_one hz.ne'];field_simp
theorem power_d (hd:0<d) (h:HasDerivAt z (r*z t) t) (hz:z t≠0 ∨ ∀ᶠ s in 𝓝 t,z s=0):
    HasDerivAt (power d ∘ z) (d*r*power d (z t)) t:=by
  rcases hz with hz|hz
  · rcases lt_or_gt_of_ne hz with hz|hz
    · have hb:HasDerivAt (-z) (r*(-z) t) t:=by simpa only [Pi.neg_apply,mul_neg] using h.neg
      have he:=power_dp hd hb (neg_pos.mpr hz)
      have hq:-(power d ∘ (-z))=power d ∘ z:=by funext t;simp [power_neg]
      simpa only [hq,Pi.neg_apply,power_neg,mul_neg,neg_neg] using he.neg
    exact power_dp hd h hz
  have he:power d ∘ z =ᶠ[𝓝 t] fun _=>0:=hz.mono fun x hx=>by simp only [comp_apply,hx,power_zero]
  rw [hz.self_of_nhds,power_zero,mul_zero];exact (hasDerivAt_const t 0).congr_of_eventuallyEq he
end Lagoon
end Chambers.Sct.Inlet
