import Signs261
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.ComputeDegree

/-! Eliminate the first coordinate in the finite equilibrium equations.
For a dense set of coefficients there is a single exceptional ordinate,
with strictly positive eliminant there. The other real roots of the
quartic are in bijection with the equilibria. -/
open Set Filter
open scoped Topology
namespace Chambers.Projection
noncomputable section

def b (f : Coeff) (y : ℝ) : ℝ := f 1 + f 4*y
def c (f : Coeff) (y : ℝ) : ℝ := f 0 + f 2*y + f 5*y^2
def e (f : Coeff) (y : ℝ) : ℝ := f 7 + f 10*y
def r (f : Coeff) (y : ℝ) : ℝ := f 6 + f 8*y + f 11*y^2

def k (f : Coeff) (y : ℝ) : ℝ := f 3 * e f y - f 9 * b f y
def l (f : Coeff) (y : ℝ) : ℝ := f 3 * r f y - f 9 * c f y
def m (f : Coeff) (y : ℝ) : ℝ := b f y * r f y - e f y * c f y

def eliminant (f : Coeff) (y : ℝ) : ℝ := (l f y)^2 - k f y * m f y

def slope (f : Coeff) : ℝ := f 3*f 10 - f 9*f 4

def pole (f : Coeff) : ℝ := -(k f 0) / slope f

structure Usable (f : Coeff) : Prop where
  res : leadResultant f ≠ 0
  nz : slope f ≠ 0
  reg : l f (pole f) ≠ 0

private def test (f : Coeff) : ℝ :=
  leadResultant f * slope f *
    (l f 0*(slope f)^2 - (f 3*f 8 - f 9*f 2)*k f 0*slope f + (f 3*f 11-f 9*f 5)*(k f 0)^2)

private theorem usable {f : Coeff} (h : test f ≠ 0) : Usable f := by
  obtain ⟨hh,hl⟩ := mul_ne_zero_iff.mp h
  obtain ⟨hr,hk⟩ := mul_ne_zero_iff.mp hh
  refine ⟨hr,hk,?_⟩
  intro he
  apply hl
  have eqn : l f 0*(slope f)^2 - (f 3*f 8 - f 9*f 2)*k f 0*slope f +
      (f 3*f 11-f 9*f 5)*(k f 0)^2 = l f (pole f)*(slope f)^2 := by
    unfold pole l c r
    field_simp
    ring
  rw [eqn,he,zero_mul]

private theorem analytic_test : AnalyticOnNhd ℝ test univ := by
  intro f _
  have hp (i : Fin 12) : AnalyticAt ℝ (fun g : Coeff => g i) f :=
    (ContinuousLinearMap.proj i : Coeff →L[ℝ] ℝ).analyticAt f
  have hR : AnalyticAt ℝ leadResultant f :=
    ((((hp 3).mul (hp 11)).sub ((hp 5).mul (hp 9))).pow 2).sub
      ((((hp 3).mul (hp 10)).sub ((hp 4).mul (hp 9))).mul
        (((hp 4).mul (hp 11)).sub ((hp 5).mul (hp 10))))
  have hS : AnalyticAt ℝ slope f := ((hp 3).mul (hp 10)).sub ((hp 9).mul (hp 4))
  have hK : AnalyticAt ℝ (fun g => k g 0) f := by
    simp only [k,e,b,mul_zero,add_zero]
    exact ((hp 3).mul (hp 7)).sub ((hp 9).mul (hp 1))
  have hL : AnalyticAt ℝ (fun g => l g 0) f := by
    simp only [l,r,c,pow_two,mul_zero,add_zero]
    exact ((hp 3).mul (hp 6)).sub ((hp 9).mul (hp 0))
  exact (hR.mul hS).mul
    (((hL.mul (hS.pow 2)).sub
      (((((hp 3).mul (hp 8)).sub ((hp 9).mul (hp 2))).mul hK).mul hS)).add
      ((((hp 3).mul (hp 11)).sub ((hp 9).mul (hp 5))).mul (hK.pow 2)))

/-- Density is used for the count after the separate proof of persistence. -/
theorem usable_near {f : Coeff} {P : Coeff → Prop} (h : ∀ᶠ g in 𝓝 f, P g) :
    ∃ g : Coeff, P g ∧ Usable g := by
  by_contra! he
  have hz : test =ᶠ[𝓝 f] fun _ => (0:ℝ) := h.mono fun g hg =>
    Classical.byContradiction fun hne => he g hg (usable hne)
  have h0 := analytic_test.eq_of_eventuallyEq analyticOnNhd_const hz
  let sample : Coeff := fun i => if i.val = 3 ∨ i.val = 6 ∨ 10 ≤ i.val then 1 else 0
  have hn := congrFun h0 sample
  norm_num [test,slope,k,l,b,c,e,r,leadResultant,Binary.resultant,sample] at hn

variable {f : Coeff} {p q : Plane} {y : ℝ}

theorem k_eq (h : Usable f) (y : ℝ) : k f y = slope f * (y - pole f) := by
  have hp : slope f * pole f = -(k f 0) := by
    unfold pole
    field_simp [h.nz]
  rw [mul_sub,hp]
  unfold k slope b e
  ring

theorem at_pole (h : Usable f) : 0 < eliminant f (pole f) := by
  simp only [eliminant,k_eq h,sub_self,mul_zero,zero_mul,sub_zero]
  exact sq_pos_of_ne_zero h.reg

theorem no_pole (h : Usable f) (hy : eliminant f y = 0) : k f y ≠ 0 := by
  rw [k_eq h]
  refine mul_ne_zero h.nz (sub_ne_zero.mpr ?_)
  intro he
  rw [he] at hy
  exact (at_pole h).ne' hy

theorem equilibrium_iff :
    vel f p = 0 ↔
      f 3*p.1^2 + b f p.2*p.1 + c f p.2 = 0 ∧
      f 9*p.1^2 + e f p.2*p.1 + r f p.2 = 0 := by
  have h₁ : (vel f p).1 = f 3*p.1^2 + b f p.2*p.1 + c f p.2 := by
    simp only [vel,hom,b,c]; ring
  have h₂ : (vel f p).2 = f 9*p.1^2 + e f p.2*p.1 + r f p.2 := by
    simp only [vel,hom,e,r]; ring
  simp only [Prod.ext_iff, h₁,h₂, Prod.fst_zero,Prod.snd_zero]

theorem eliminate (hp : vel f p = 0) :
    l f p.2 = -k f p.2*p.1 ∧ m f p.2 = k f p.2*p.1^2 := by
  obtain ⟨hp,hq⟩ := equilibrium_iff.mp hp
  constructor
  · unfold l k
    linear_combination f 3*hq - f 9*hp
  · unfold m k
    linear_combination b f p.2*hq - e f p.2*hp

theorem project (hp : vel f p = 0) : eliminant f p.2 = 0 := by
  rw [eliminant,(eliminate hp).1,(eliminate hp).2]
  ring

theorem inj (h : Usable f) (hp : vel f p = 0) (hq : vel f q = 0) (he : p.2 = q.2) : p = q := by
  have h1 := (eliminate hp).1
  have h2 := (eliminate hq).1
  rw [he] at h1
  exact Prod.ext (mul_left_cancel₀ (neg_ne_zero.mpr (no_pole h (project hq))) (h1.symm.trans h2)) he

theorem recover (h : Usable f) (hy : eliminant f y = 0) :
    vel f (-l f y / k f y,y) = 0 := by
  have hn := no_pole h hy
  apply equilibrium_iff.mpr
  dsimp only
  constructor
  · have he : f 3*(-l f y / k f y)^2 + b f y*(-l f y / k f y) + c f y =
        f 3 * eliminant f y/(k f y)^2 := by
        field_simp
        unfold eliminant k l m
        ring
    rw [he,hy,mul_zero,zero_div]
  · have he : f 9*(-l f y / k f y)^2 + e f y*(-l f y / k f y) + r f y =
        f 9 * eliminant f y/(k f y)^2 := by
        field_simp
        unfold eliminant k l m
        ring
    rw [he,hy,mul_zero,zero_div]

/-- The polynomial divided difference extends continuously to the diagonal. -/
def divided (f : Coeff) (y t : ℝ) : ℝ :=
  (l f t + l f y) * (f 3*(f 8+f 11*(t+y))-f 9*(f 2+f 5*(t+y))) -
  slope f * m f y - k f t *
    (f 4 * r f y + b f t * (f 8+f 11*(t+y)) -
     f 10 * c f y - e f t * (f 2+f 5*(t+y)))

theorem divided_continuous (f : Coeff) (y : ℝ) : Continuous (divided f y) := by
  unfold divided l k m b c e r
  fun_prop

theorem eliminant_continuous (f : Coeff) : Continuous (eliminant f) := by
  unfold eliminant l k m b c e r
  fun_prop

theorem difference (f : Coeff) (y t : ℝ) :
    eliminant f t - eliminant f y = (t-y)*divided f y t := by
  have h₁ : l f t - l f y = (t-y)*(f 3*(f 8+f 11*(t+y))-f 9*(f 2+f 5*(t+y))) := by
    unfold l r c; ring
  have h₂ : k f t - k f y = (t-y)*slope f := by unfold k e b slope; ring
  have h₃ : m f t - m f y = (t-y)*
      (f 4 * r f y + b f t * (f 8+f 11*(t+y)) -
        f 10 * c f y - e f t * (f 2+f 5*(t+y))) := by
    unfold m b c e r; ring
  unfold eliminant divided
  linear_combination (l f t + l f y)*h₁ - m f y*h₂ - k f t*h₃

theorem derivative_det (hp : vel f p = 0) :
    divided f p.2 p.2 = -k f p.2 * det f p := by
  have h₁ : c f p.2 = -f 3*p.1^2-b f p.2*p.1 := by
    linear_combination (equilibrium_iff.mp hp).1
  have h₂ : r f p.2 = -f 9*p.1^2-e f p.2*p.1 := by
    linear_combination (equilibrium_iff.mp hp).2
  rw [divided, (eliminate hp).1,(eliminate hp).2,h₁,h₂]
  unfold det slope b e
  ring

open Polynomial in
private def poly (f : Coeff) : Polynomial ℝ :=
  let A := C (f 3)
  let B := C (f 1) + C (f 4)*X
  let T := C (f 0) + C (f 2)*X + C (f 5)*X^2
  let D := C (f 9)
  let E := C (f 7) + C (f 10)*X
  let F := C (f 6) + C (f 8)*X + C (f 11)*X^2
  (A*F - D*T)^2 - (A*E-D*B)*(B*F-E*T)

private theorem eval (f : Coeff) (y : ℝ) : (poly f).eval y = eliminant f y := by
  simp only [poly,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_X,eliminant,k,l,m,b,c,e,r]

private theorem degree (f : Coeff) : (poly f).natDegree ≤ 4 := by
  unfold poly
  dsimp only
  compute_degree!

theorem card_bound (h : Usable f) {S : Finset Plane}
    (hs : ∀ p ∈ S, vel f p = 0) : S.card ≤ 4 := by
  classical
  have hi : Set.InjOn Prod.snd (S : Set Plane) := fun p hp q hq he => inj h (hs p hp) (hs q hq) he
  have hn : poly f ≠ 0 := by
    intro he
    have hh := at_pole h
    rw [← eval,he,Polynomial.eval_zero] at hh
    exact lt_irrefl _ hh
  rw [← Finset.card_image_of_injOn hi]
  apply le_trans _ (degree f)
  apply Polynomial.card_le_degree_of_subset_roots
  intro y hy
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
  apply (Polynomial.mem_roots hn).mpr
  change (poly f).eval p.2 = 0
  rw [eval,project (hs _ hp)]

end
end Chambers.Projection
