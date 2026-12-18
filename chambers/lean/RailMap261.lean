import Rail261

/-! Projection to the residual line along rays. At a saddle
the velocity on the projected line changes sign. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Wheel.Rail
open Chambers.Affine
variable {g : Coeff} {p : Plane} (r : Rail g)

def line (x : ℝ) : Plane := (x-r.b,x/r.m)
def W (p : Plane) := r.b*r.S p/(r.b-r.L p)

theorem lineL (x : ℝ) : r.L (r.line x) = 0 := by
  simp [L,S,line]; field_simp [r.skew]; ring

theorem Wline (h : r.L p = 0) : r.W p = r.S p := by
  rw [W,h,sub_zero,mul_div_cancel_left₀ _ r.width.ne']

theorem tell (h : r.L p = 0) : r.line (r.S p) = p := by
  apply Prod.ext
  · change r.S p-r.b = p.1
    unfold L at h; linarith only [h]
  change r.m*p.2/r.m = p.2
  exact mul_div_cancel_left₀ _ r.skew

theorem den (h : r.L p ≤ 0) : 0 < r.b-r.L p := sub_pos.mpr (h.trans_lt r.width)
theorem contW (h : r.L p ≤ 0) : ContinuousAt r.W p :=
  (continuousAt_const.mul r.contS.continuousAt).div (continuousAt_const.sub r.contL.continuousAt)
    (r.den h).ne'

theorem projected (h : r.L p < 0) : ∃ s ∈ Ioo (0:ℝ) 1, r.line (r.W p) = s • p := by
  have he := r.den h.le
  refine ⟨r.b/(r.b-r.L p),⟨div_pos r.width he,(div_lt_one he).mpr (by linarith)⟩,?_⟩
  ext <;> simp [line,W] <;> field_simp [he.ne',r.skew] <;> simp [L,S,r.width.ne'] <;> ring

theorem dW {z : ℝ → Plane} (h : z 0 = p) (hn : r.L p ≤ 0) (hh : HasDerivAt z (-r.m • vel g p) 0) :
    HasDerivAt (fun t => r.W (z t)) (r.b*r.m^2*spin g p/(r.b-r.L p)^2) 0 := by
  have hu := (r.dS hh).const_mul r.b
  have hv := (hasDerivAt_const (0:ℝ) r.b).sub (r.dL hh)
  have hd := hu.div hv (show r.b-r.L (z 0) ≠ 0 by rw [h]; exact (r.den hn).ne')
  have he : r.b*(-r.m*r.m*r.V p)*(r.b-r.L p)-r.b*r.S p*(0-(-r.m*r.U p)) =
      r.b*r.m^2*spin g p := by unfold L S V Rail.U spin wedge; ring
  simp only [Pi.sub_apply,h,he] at hd
  exact hd

theorem coefficients : g 1 = 0 ∧ g 2 = -r.c*r.b ∧ g 3 = 0 ∧ g 4 = -r.c ∧ g 5 = r.c*r.m := by
  have h0 := r.field (0,0)
  have h1 := r.field (0,1)
  have h2 := r.field (0,-1)
  have h3 := r.field (1,0)
  have h4 := r.field (-1,0)
  have h5 := r.field (1,1)
  simp [vel,hom] at h0 h1 h2 h3 h4 h5
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [h0,h1,h2,h3,h4,h5]

def speed (x : ℝ) :=
  g 7+g 8/r.m+2*g 9*(x-r.b)+g 10*(2*x-r.b)/r.m+2*g 11*x/r.m^2

theorem det_line (x : ℝ) : det g (r.line x) = -r.c*x*r.speed x := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := r.coefficients
  simp [det,line,speed,h1,h2,h3,h4,h5]
  field_simp [r.skew]; ring

theorem derivative (x : ℝ) : HasDerivAt (fun y => r.V (r.line y)) (r.speed x) x := by
  let a := g 9+g 10/r.m+g 11/r.m^2
  let b := g 7+g 8/r.m-2*g 9*r.b - g 10*r.b/r.m
  let c := g 6-g 7*r.b+g 9*r.b^2
  have he : (fun y => r.V (r.line y)) = fun y => a*y^2+b*y+c := by
    funext y; simp [a,b,c,V,line,vel,hom]; field_simp [r.skew]; ring
  rw [he,show r.speed x = a*(2*x)+b by unfold speed a b; field_simp [r.skew]; ring]
  simpa using ((((hasDerivAt_id' x).pow 2).const_mul a).add
    ((hasDerivAt_id' x).const_mul b)).add_const c

theorem lower (hl : r.L p = 0) (hm : vel g p = 0) (hs : det g p < 0) (hn : r.S p ≤ 0) :
    ∀ᶠ x in 𝓝 (r.S p), x < r.S p → 0 < r.V (r.line x) := by
  have hd := r.det_line (r.S p)
  rw [r.tell hl] at hd
  have he : r.speed (r.S p) < 0 := neg_of_mul_neg_right (hd ▸ hs)
    (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr r.scale.le) hn)
  have hz : -r.V (r.line (r.S p)) = 0 := by rw [r.tell hl]; simp [V,hm]
  have hh := rising_sign (u:=fun x => -r.V (r.line x))
    ((r.derivative (r.S p)).neg.deriv.symm ▸ neg_pos.mpr he) hz
  exact eventually_nhdsWithin_iff.mp (hh.2.mono (fun _ h => neg_neg_iff_pos.mp h))

end Chambers.Wheel.Rail
