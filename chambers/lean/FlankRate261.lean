import FlankRoots261
open Set Filter FourCycles
open scoped Topology
noncomputable section
namespace ChamberInputs.Flank
variable {p : DoubleParams} {a b c m y i j : ℝ}

def Rate (y : ℝ) (f : ℝ → ℝ) (v : ℝ) := HasDerivAt f (f y*v) y
theorem Rate.mul {f g : ℝ → ℝ} {v w : ℝ} (h : Rate y f v) (k : Rate y g w) :
    Rate y (f*g) (v+w) := by
  exact (HasDerivAt.mul h k).congr_deriv (by simp only [Pi.mul_apply];ring)
def ratio (a b y : ℝ) := (y-a)/(y-b)
def speed (a b y : ℝ) := (a-b)/((y-a)*(y-b))
theorem velocity (ha : y≠a) (hb : y≠b) : Rate y (ratio a b) (speed a b y) := by
  have u := sub_ne_zero.mpr ha
  have v := sub_ne_zero.mpr hb
  have he := ((hasDerivAt_id' y).sub_const a).div ((hasDerivAt_id' y).sub_const b) v
  exact he.congr_deriv (by unfold ratio speed;field_simp;ring)

def factor (p : DoubleParams) (a b c m i j : ℝ) :=
  (fun y : ℝ => p.C*p.S y) * ratio a 0 * ratio b 0 * ratio c i * ratio m j
def sum (p : DoubleParams) (a b c m i j y : ℝ) :=
  p.k/y+speed a 0 y+speed b 0 y+speed c i y+speed m j y

theorem Four.value (h : Four p a b c m) (hi : ∀x,p.A x=(x-i)*(x-j)) (hy : 0<y) :
    p.D y=factor p a b c m i j y := by
  have he := (eq_div_iff (pow_ne_zero 2 hy.ne')).mpr ((mul_comm _ _).trans (h.eval hy.ne'))
  rw [DoubleParams.D,DoubleParams.N,hi,he]
  unfold factor ratio
  simp only [Pi.mul_apply,sub_zero,div_eq_mul_inv,mul_inv_rev,←inv_pow]
  ring

theorem Four.rule (h : Four p a b c m) (hp : p.regular) (hi : ∀x,p.A x=(x-i)*(x-j))
    (hy : 0<y) (hA : p.A y≠0) (hD : p.D y≠0) :
    -(p.slope y*p.Fd y) = p.D y * sum p a b c m i j y := by
  have hr : p.R y≠0 := by intro hv;exact hD (by simp [DoubleParams.D,DoubleParams.N,hv])
  have he := (h.eval hy.ne').symm.trans_ne (mul_ne_zero (pow_ne_zero _ hy.ne') hr)
  simp only [mul_ne_zero_iff,sub_ne_zero] at he
  obtain ⟨⟨⟨⟨_,ha⟩,hb⟩,hc⟩,hm⟩ := he
  obtain ⟨hx,hz⟩ : y≠1 ∧ y≠p.K := by simpa only [DoubleParams.A,mul_ne_zero_iff,sub_ne_zero] using hA
  rw [hi] at hA
  obtain ⟨hi',hj'⟩ : y≠i ∧ y≠j := by simpa only [mul_ne_zero_iff,sub_ne_zero] using hA
  have hv : Rate y (fun x => p.C*p.S x) (p.k/y) := ((p.S_deriv hy).const_mul _).congr_deriv (by ring)
  have hw : Rate y (factor p a b c m i j) (sum p a b c m i j y) :=
    (((hv.mul (velocity ha hy.ne')).mul (velocity hb hy.ne')).mul (velocity hc hi')).mul (velocity hm hj')
  have he : p.D =ᶠ[𝓝 y] factor p a b c m i j :=
    (eventually_gt_nhds hy).mono fun _ hz => h.value hi hz
  exact (p.D_deriv hp hy hx hz).unique ((HasDerivAt.congr_of_eventuallyEq hw he).congr_deriv (by rw [h.value hi hy]))

theorem Four.down (h : Four p a b c m) (hp : p.regular) (hi : ∀x,p.A x=(x-i)*(x-j))
    (hy : 0<y) (hs : p.D y*sum p a b c m i j y<0) : 0<p.slope y*p.A y := by
  have hv : p.D y≠0 := left_ne_zero_of_mul hs.ne
  have hx : p.A y≠0 := by intro hx;exact hv (by simp [DoubleParams.D,DoubleParams.N,hx])
  rw [←h.rule hp hi hy hx hv,neg_lt_zero,DoubleParams.Fd,←mul_div_assoc,←mul_assoc] at hs
  exact pos_of_mul_pos_left ((div_pos_iff_of_pos_right (pow_pos hy 3)).mp hs) (p.S_pos hy).le
end ChamberInputs.Flank