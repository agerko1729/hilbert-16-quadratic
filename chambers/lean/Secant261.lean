import Signs261

/-! Weak clockwise mark at the origin. The other zero on the
horizontal secant is (1,0). -/
noncomputable section
namespace Chambers.Double

def secant (a b c μ : ℝ) : Coeff := ![0,0,1,0,-a,b,0,-1,0,1,μ,c]

variable (a b c μ : ℝ)

theorem motion (u : Plane) : vel (secant a b c μ) u =
    (u.2*(1+b*u.2-a*u.1),-u.1+u.1^2+μ*u.1*u.2+c*u.2^2) := by
  ext <;> simp [vel,hom,secant]; ring

theorem trace (u : Plane) : tr (secant a b c μ) u = μ*u.1+(2*c-a)*u.2 := by
  simp [tr,secant]; ring

theorem determinant (u : Plane) : det (secant a b c μ) u =
    -a*u.2*(μ*u.1+2*c*u.2)-(1+2*b*u.2-a*u.1)*(-1+2*u.1+μ*u.2) := by
  change (0+2*0*u.1+(-a)*u.2)*(0+μ*u.1+2*c*u.2)-(1+(-a)*u.1+2*b*u.2)*(-1+2*1*u.1+μ*u.2)=_
  ring

theorem origin : vel (secant a b c μ) 0 = 0 ∧ tr (secant a b c μ) 0 = 0 ∧
    det (secant a b c μ) 0 = 1 := by simp [motion,trace,determinant]

theorem other : vel (secant a b c μ) (1,0) = 0 ∧ tr (secant a b c μ) (1,0) = μ ∧
    det (secant a b c μ) (1,0) = a-1 := by simp [motion,trace,determinant]; ring

def poly (r : ℝ) := (1-a)*r^2+(μ+b)*r+c
def point (r : ℝ) := (r/(a*r-b),1/(a*r-b))

theorem solve (u : Plane) (h : vel (secant a b c μ) u = 0) :
    u = 0 ∨ u = (1,0) ∨ ∃ r, poly a b c μ r = 0 ∧ a*r-b ≠ 0 ∧ u = point a b r := by
  rw [motion] at h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change u.2*(1+b*u.2-a*u.1) = 0 at hx
  change -u.1+u.1^2+μ*u.1*u.2+c*u.2^2 = 0 at hy
  by_cases h₁ : u.2 = 0
  · rw [h₁] at hy
    have hh : u.1*(u.1-1)=0 := by linear_combination hy
    rcases mul_eq_zero.mp hh with h|h
    · exact .inl (Prod.ext h h₁)
    · exact .inr (.inl (Prod.ext (sub_eq_zero.mp h) h₁))
  have he := (mul_eq_zero.mp hx).resolve_left h₁
  let r := u.1 / u.2
  have heq : a*r-b = 1/u.2 := by unfold r; field_simp; linarith
  right; right
  refine ⟨r,?_,by rw [heq]; exact one_div_ne_zero h₁,?_⟩
  · unfold poly r
    field_simp
    linear_combination hy + u.1*he
  · unfold point
    rw [heq]
    simp [r,h₁]

theorem root {r : ℝ} (he : poly a b c μ r = 0) (hn : a*r-b ≠ 0) :
    vel (secant a b c μ) (point a b r) = 0 ∧
    tr (secant a b c μ) (point a b r) = (μ*r + 2*c-a)/(a*r-b) ∧
    det (secant a b c μ) (point a b r) = (2*(1-a)*r+(μ+b))/(a*r-b) := by
  unfold poly at he
  rw [motion,trace,determinant]
  simp only [point]
  refine ⟨?_,?_,?_⟩
  · have hn' : r*a-b ≠ 0 := by rwa [mul_comm]
    ext <;> dsimp <;> field_simp [hn,hn']
    · ring
    · linear_combination he
  · field_simp; ring
  · field_simp
    linear_combination -2*a*he

end Chambers.Double
