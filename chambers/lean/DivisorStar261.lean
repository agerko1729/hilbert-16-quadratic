import Inward261
import WallForm261
import DulacBoundary261

/-! A first-contact argument for a smooth Dulac divisor on
the star of a periodic orbit about the origin. Positivity on
a single ray suffices. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Beam
open Chambers.Affine
variable {f : Coeff} {z : ℝ → Plane} {V : Plane → ℝ} {β : ℝ}

theorem interior_turn (h : vel f 0 = 0) (hc : CW f 0) {u : Plane}
    (ht : wedge u (vel f u) < 0) {t : ℝ} (hp : 0 < t) (hr : t ≤ 1) :
    wedge u (vel f (t • u)) < 0 := by
  have hn : u ≠ 0 := by intro he; simp [he,wedge] at ht
  have he : wedge u (vel f (t • u)) =
      t^2*wedge u (vel f u) + t*(1-t)*wedge u (act (jac f 0) u) := by
    have hx : f 0 = 0 ∧ f 6 = 0 := by simpa [vel,hom,Prod.ext_iff] using h
    simp [vel,hom,hx.1,hx.2,jac,act,wedge]; ring
  rw [he]
  exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sq_pos_of_pos hp) ht)
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp.le (sub_nonneg.mpr hr)) (hc _ hn).le)

theorem transfer (L : Plane →L[ℝ] ℝ) {a u v : Plane} (h : L a = 0)
    (hu : wedge a u < 0) (hv : wedge a v < 0) (hd : 0 < L u) : 0 < L v := by
  have he : wedge a u • v = wedge a v • u - wedge u v • a := by
    ext <;> simp [wedge] <;> ring
  have ht := congrArg L he
  simp only [map_smul,map_sub,h,smul_eq_mul,mul_zero,sub_zero] at ht
  exact pos_of_mul_neg_right (ht.symm ▸ mul_neg_of_neg_of_pos hv hd) hu.le

def star (V : Plane → ℝ) (x : Plane) := ∀ r ∈ Icc (0:ℝ) 1, 0 < V (r • x)
def crosses (f : Coeff) (V : Plane → ℝ) := ∀ x, V x = 0 → 0 < fderiv ℝ V x (vel f x)

theorem survives {s t : ℝ} (hV : Differentiable ℝ V) (he : crosses f V)
    (h₀ : 0 < V 0) (hm : vel f 0 = 0) (hc : CW f 0)
    (hz : ∀ t, HasDerivAt z (vel f (z t)) t)
    (hu : ∀ t, wedge (z t) (vel f (z t)) < 0)
    (hs : star V (z s)) (hst : s ≤ t) : star V (z t) := by
  let H := fun r : ℝ × ℝ => V (r.2 • z r.1)
  have hh : Continuous H :=
    hV.continuous.comp (continuous_snd.smul
      ((continuous_iff_continuousAt.mpr fun t => (hz t).continuousAt).comp continuous_fst))
  apply inward isCompact_Icc hh hs _ hst
  intro t hr u hp h
  change V (u • z t) = 0 at h
  have hp' : 0 < u := hp.1.lt_of_ne (by
    intro hn
    rw [←hn,zero_smul] at h
    exact h₀.ne' h)
  let L := fderiv ℝ V (u • z t)
  have hd : HasFDerivAt V L (u • z t) := (hV _).hasFDerivAt
  have hm' : HasDerivAt (fun r => H (r,u)) (L (u • vel f (z t))) t :=
    hd.comp_hasDerivAt t ((hz t).const_smul u)
  rw [hm'.deriv,map_smul,smul_eq_mul]
  apply mul_pos hp'
  have h' := he _ h
  rcases hp.2.eq_or_lt with rfl|he'
  · simpa [L] using h'
  have hx : HasDerivAt (fun r => V (r • z t)) (L (z t)) u := by
    have hh : HasDerivAt (fun r : ℝ => r • z t) (z t) u := by
      simpa using (hasDerivAt_id' u).smul_const (z t)
    exact hd.comp_hasDerivAt u hh
  have hj : IsLocalMin (fun r => V (r • z t)) u := by
    filter_upwards [Icc_mem_nhds hp' he'] with r hri
    rw [h]
    exact hr r hri
  exact transfer L (hx.deriv.symm.trans hj.deriv_eq_zero)
    (interior_turn hm hc (hu t) hp' hp.2) (hu t) h'

end Chambers.Beam
