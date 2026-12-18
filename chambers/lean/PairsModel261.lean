import Unfold261
import Divisor261

/-! Oscillator coordinates for pair witnesses. Finite equilibria
are parameterized by the real roots of a cubic in the slope. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Pairs
open Chambers.Affine
abbrev Params := ℝ × ℝ × ℝ

def h (p : Params) := p.1
def n (p : Params) := p.2.1
def d (p : Params) := p.2.2
def c (p : Params) := (1-2*h p*n p)/3
def u (p : Params) := h p*d p-c p
def F (p : Params) : Coeff := ![0,0,1,u p,d p+2*n p,c p,0,-1,0,0,1+u p,d p]
def G (p : Params) (r : ℝ) := u p*r^3+(d p+2*n p)*r^2+(1+u p+c p)*r+d p
def grad (p : Params) (r : ℝ) := 3*u p*r^2+2*(d p+2*n p)*r+1+u p+c p
def H (p : Params) (r : ℝ) := r^2-2*n p*r-c p
def T (p : Params) (r : ℝ) := (1+3*u p)*r+3*d p+2*n p
def Y (p : Params) (r : ℝ) := (1+r^2)/H p r
def pt (p : Params) (r : ℝ) : Plane := (r*Y p r,Y p r)

theorem origin (p : Params) : vel (F p) 0 = 0 ∧ tr (F p) 0 = 0 ∧ det (F p) 0 = 1 ∧
    0 < (jac (F p) 0).2.1 := by simp [F,vel,hom,tr,det,jac]

theorem motion (p : Params) (x y : ℝ) : vel (F p) (x,y) =
    (y+u p*x^2+(d p+2*n p)*x*y+c p*y^2,-x+(1+u p)*x*y+d p*y^2) := by simp [vel,hom,F]

theorem solve {p : Params} {x : Plane} (hv : vel (F p) x=0) :
    x=0 ∨ ∃ r, G p r = 0 ∧ H p r ≠ 0 ∧ x = pt p r := by
  rcases x with ⟨x,y⟩
  rw [motion] at hv
  have hx := congrArg Prod.fst hv
  have hy := congrArg Prod.snd hv
  dsimp only [Prod.fst_zero,Prod.snd_zero] at hx hy
  by_cases he : y=0
  · simp [he] at hy; exact .inl (Prod.ext hy he)
  let r := x/y
  have hr : x = r*y := (div_mul_cancel₀ _ he).symm
  rw [hr] at hx hy
  have h₁ : G p r * y^2 = 0 := by unfold G; linear_combination r*hx+hy
  have h₂ : (H p r * y - (1+r^2))*y=0 := by unfold H; linear_combination r*hy-hx
  have hs := sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_right he)
  have hd : H p r ≠ 0 := left_ne_zero_of_mul (hs.symm ▸ (by positivity : 1+r^2 ≠ 0))
  have ht : y = Y p r := (eq_div_iff hd).2 ((mul_comm _ _).trans hs)
  exact .inr ⟨r,(mul_eq_zero.mp h₁).resolve_right (pow_ne_zero 2 he),hd,
    Prod.ext (hr.trans (congrArg (fun t => r*t) ht)) ht⟩

theorem root {p : Params} {r : ℝ} (hv : G p r=0) (hh : H p r ≠ 0) :
    vel (F p) (pt p r) = 0 ∧ det (F p) (pt p r) = Y p r*grad p r ∧
      tr (F p) (pt p r) = Y p r*T p r := by
  let y := Y p r
  have hh' : H p r*y = 1+r^2 := mul_div_cancel₀ _ hh
  have ha : (u p*r^2+(d p+2*n p)*r+c p)*y = -1 := by
    have he : ((u p*r^2+(d p+2*n p)*r+c p)*y+1)*(1+r^2)=0 := by
      unfold G at hv; unfold H at hh'; linear_combination r*y*hv-hh'
    linarith [(mul_eq_zero.mp he).resolve_right (show 1+r^2 ≠ 0 by positivity)]
  have hb : ((1+u p)*r+d p)*y = r := by
    unfold G at hv
    linear_combination y*hv-r*ha
  constructor
  · rw [pt,motion]
    change (y+u p*(r*y)^2+(d p+2*n p)* (r*y)*y+c p*y^2,-(r*y)+(1+u p)*(r*y)*y+d p*y^2)=0
    ext <;> simp only [Prod.fst_zero,Prod.snd_zero]
    · linear_combination y*ha
    · linear_combination y*hb
  constructor
  · change det (F p) (r*y,y) = y*grad p r
    simp [det,F,grad]
    linear_combination (1-2*(1+u p)*y)*ha + 2*y*(2*u p*r+d p+2*n p)*hb
  simp [pt,tr,T,F]
  ring

theorem pt_inj {p : Params} {r t : ℝ} (hr : H p r ≠ 0) (he : pt p r = pt p t) : r=t := by
  have hy : Y p r ≠ 0 := div_ne_zero (by positivity) hr
  have ht : Y p r = Y p t := congrArg Prod.snd he
  have hx : r*Y p r = t*Y p t := congrArg Prod.fst he
  rw [←ht] at hx
  exact mul_right_cancel₀ hy hx

open FourCycles.Focus.General (mode Quad R K D4_formula)
open FourCycles.Confinement (freq)

def osc (p : Params) : Quad := ⟨u p,-(d p+2*n p),c p,0,1+u p,-d p⟩

theorem model (p : Params) : mode (field (F p)) 0 = osc p := by
  let A := field (F p)
  have h : freq A 0 = 1 := by simp [freq,A,field_det,(origin p).2.2.1]
  have hr : R A 0 = 0 := by simp [R,A,field,F,FourCycles.Poly.dx]
  have hk : K A 0 = -1 := by rw [K,h]; simp [A,field,F,FourCycles.Poly.dx]
  change mode A 0 = _
  unfold mode
  simp only [FourCycles.Focus.General.poly,FourCycles.Focus.General.wave,FourCycles.Focus.General.back,
    FourCycles.Focus.General.frame,hr,hk]
  simp [FourCycles.Focus.General.original,A,field,F,osc]
  ring

theorem first (p : Params) : Hopf.first (F p) 0 = 0 := by
  rw [Hopf.first,model,D4_formula]
  dsimp [osc,u,c]
  ring

end Chambers.Pairs
