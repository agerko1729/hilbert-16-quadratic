import OvalDown261

/-! Coordinates from factoring the equilibrium quartic. The two
    real roots are 1 and -1/D. The remaining quadratic is definite. -/
noncomputable section
namespace Chambers.Fence.Fact
open Offset (Raw)

structure Shape where
  q : ℝ
  D : ℝ
  s : ℝ
  P : ℝ

def M : Plane := (-1,1)
namespace Shape
variable (u : Shape) (b y : ℝ)
def N : Plane := (u.D,-1/u.D)
def d := u.q*(1-u.D-u.s)
def quad := 1+u.s*y+u.P*y^2
def curve : Raw :=
  ⟨u.q,b,-u.q*u.D*u.P,u.d,u.q*((u.D-1)*u.P-u.D*u.s),
    b+u.q*(u.P+(u.D-1)*u.s-u.D),1⟩
def start := 1+2*u.q-u.d
def stop := u.D*(u.d+(1+2*u.q)*u.D)
def edge := max 0 u.start
def width := 4*(1-u.q)*u.q*u.D*u.P

structure Base : Prop where
  lo : 0<u.q
  hi : u.q<1
  right : 0<u.D
  gap : u.s^2<4*u.P

theorem quartic (hy : y≠0) :
    y^2 * (vel (u.curve b).make (-1/y,y)).1 = u.q*(1-y)*(1+u.D*y)*u.quad y := by
  simp [vel,hom,Raw.make,curve,d,quad];field_simp;ring
theorem top : vel (u.curve b).make M=0 := by
  ext <;> simp [vel,hom,Raw.make,curve,d,M] <;> ring
theorem bot (hd : u.D≠0) : vel (u.curve b).make u.N=0 := by
  ext <;> simp [vel,hom,Raw.make,curve,d,N] <;> field_simp <;> ring
theorem dm : det (u.curve b).make M=u.q*(1+u.D)*u.quad 1 := by
  simp [det,Raw.make,curve,d,M,quad];ring
theorem dn (hd : u.D≠0) : det (u.curve b).make u.N=u.D*u.q*(1+u.D)*u.quad (-1/u.D) := by
  simp [det,Raw.make,curve,d,N,quad];field_simp;ring
theorem tm : tr (u.curve b).make M=b-u.start := by
  simp [tr,Raw.make,curve,start,M];ring
theorem tn (hd : u.D≠0) : tr (u.curve b).make u.N=(u.stop-b)/u.D := by
  simp [tr,Raw.make,curve,stop,N];field_simp;ring
theorem slide (t : ℝ) : u.curve (b+t)=shear (u.curve b) t := by
  simp [curve,shear];ring
theorem cont : Continuous (fun b => (u.curve b).make) := by
  unfold curve Raw.make;fun_prop

variable {u b}
theorem Base.solid (h : u.Base) : 0<u.quad y := by
  by_cases hz : y=0
  · simp [quad,hz]
  unfold quad
  linarith only [sq_nonneg (2+u.s*y),mul_lt_mul_of_pos_right h.gap (sq_pos_of_ne_zero hz)]

theorem Base.zeros (h : u.Base) (v : Plane) (hv : vel (u.curve b).make v=0) : v=M ∨ v=u.N := by
  obtain ⟨x,y⟩ := v
  have hh := congrArg Prod.snd hv
  simp [vel,hom,Raw.make,curve] at hh
  have hy : y≠0 := by rintro rfl;simp at hh
  have hx : x= -1/y := (eq_div_iff hy).mpr (by linarith only [hh])
  have hf := u.quartic b y hy
  rw [←hx,hv] at hf
  simp only [Prod.fst_zero,mul_zero] at hf
  have hf := (mul_eq_zero.mp hf.symm).resolve_right (h.solid y).ne'
  rcases mul_eq_zero.mp hf with hl|hr
  · have he := (sub_eq_zero.mp ((mul_eq_zero.mp hl).resolve_left h.lo.ne')).symm
    left;simp [M,hx,he]
  right
  have he : y= -1/u.D := (eq_div_iff h.right.ne').mpr (by linarith only [hr])
  have ha : x=u.D := mul_right_cancel₀ hy (by linarith only [hh,hr])
  simp [N,ha,he]

theorem Base.ends (h : u.Base) (hg : b^2<u.width) : Ends (u.curve b) M u.N := by
  have hk : 0<1+u.D := by linarith only [h.right]
  have hgap : b^2+4*(1-u.q)*(-u.q*u.D*u.P)<0 := by unfold width at hg;linarith only [hg]
  refine ⟨⟨h.lo,h.hi,hgap,zero_lt_one⟩,zero_lt_one,div_neg_of_neg_of_pos (by norm_num) h.right,
    u.top b,u.bot b h.right.ne',?_,?_,h.zeros⟩
  · rw [dm]
    exact mul_pos (mul_pos h.lo hk) (h.solid 1)
  rw [dn _ _ h.right.ne']
  exact mul_pos (mul_pos (mul_pos h.right h.lo) hk) (h.solid _)

end Shape
end Chambers.Fence.Fact
