import WheelGuard261

/-! Slope coordinates in a frame aligned with a prescribed ray. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine

structure Face where
  e : Plane
  nonzero : e ≠ 0

namespace Face
variable (B : Face) {f : Coeff} {x : ℝ → Plane} {z : ℝ → Space} {t : ℝ} {p : Plane}

def M : Matrix2 := (B.e,perp B.e)
def N : Matrix2 := inv B.M
def F (f : Coeff) := change B.N 0 f

theorem posM : 0 < determinant B.M := by
  rw [M,determinant,wedge_perp]
  exact sq_pos B.nonzero

theorem posN : 0 < determinant B.N := det_inv_pos B.posM
theorem push (f : Coeff) : Pushes B.N 0 f (B.F f) := change_spec _ _ _ B.posN.ne'
theorem speed (f : Coeff) (p : Plane) : vel (B.F f) (act B.N p) = act B.N (vel f p) := by
  simpa using (B.push f).forward p
theorem base (h : Rotor f) : vel (B.F f) 0 = 0 := by simpa [act_zero,h.base] using B.speed f 0

def X (p : Plane) := (act B.N p).1
def Y (p : Plane) := (act B.N p).2
def u (p : Plane) := B.Y p / B.X p
def dir (r : ℝ) := act B.M (1,r)
def point (r a : ℝ) := a • B.dir r

theorem dir_ne (r : ℝ) : B.dir r ≠ 0 := SaddleForm.nonzero_act B.posM.ne' (by simp)
theorem point_frame (r a : ℝ) : act B.N (B.point r a) = (a,a*r) := by
  rw [point,dir,act_scale,N,inv_act _ _ B.posM.ne']
  simp
theorem x_point (r a : ℝ) : B.X (B.point r a) = a := congrArg Prod.fst (B.point_frame _ _)
theorem u_point {a : ℝ} (ha : a ≠ 0) (r : ℝ) : B.u (B.point r a) = r := by
  simp [u,Y,X,B.point_frame,ha]
theorem mid : B.point 0 1 = B.e := by simp [point,dir,M,act]
theorem x_mid : B.X B.e = 1 := by rw [←B.mid,x_point]
theorem u_mid : B.u B.e = 0 := by rw [←B.mid,u_point _ one_ne_zero]

theorem view (hx : B.X p ≠ 0) : act B.N p = (B.X p,B.X p*B.u p) := by
  rw [u,mul_div_cancel₀ _ hx]
  rfl

theorem coords (hx : B.X p ≠ 0) : p = B.point (B.u p) (B.X p) := by
  have he : act B.N p = act B.N (B.point (B.u p) (B.X p)) := by rw [B.point_frame,B.view hx]
  have hh := congrArg (act B.M) he
  simpa only [N,act_inv _ _ B.posM.ne'] using hh

theorem cont_x : Continuous B.X := by unfold X act; fun_prop
theorem cont_dir : Continuous B.dir := by unfold dir act; fun_prop
theorem cont_u (hx : B.X p ≠ 0) : ContinuousAt B.u p :=
  (show Continuous B.Y by unfold Y act; fun_prop).continuousAt.div B.cont_x.continuousAt hx

def growth (f : Coeff) (a r : ℝ) := Polar.A (B.F f) r+a*Polar.P (B.F f) r
def angular (f : Coeff) (a r : ℝ) := Polar.rate (B.F f) a r

theorem field_spin (hf : Rotor f) (a r : ℝ) :
    determinant B.N * spin f (B.point r a) = a^2 * B.angular f a r := by
  rw [spin,←act_wedge,←B.speed,B.point_frame,
    show ((a,a*r):Plane) = a • (1,r) by simp,wedge_scale₁]
  rw [show (a:ℝ) • ((1,r):Plane) = (a,a*r) by simp,Polar.wedge_rate (B.base hf)]
  unfold angular; ring

theorem positive (hf : Rotor f) (a r : ℝ) (hs : 0 < spin f (B.point r a)) :
    0 < B.angular f a r := by
  have hh := mul_pos B.posN hs
  rw [B.field_spin hf] at hh
  exact pos_of_mul_pos_right hh (sq_nonneg _)

theorem inward (hf : Rotor f) {g : Coeff} (hg : Rotor g) {r a : ℝ} (ha : 0 < a)
    (hw : 0 ≤ wedge (vel g (B.point r a)) (vel f (B.point r a))) :
    B.growth f a r * B.angular g a r ≤ B.growth g a r * B.angular f a r := by
  have hh := mul_nonneg B.posN.le hw
  rw [←act_wedge,←B.speed,←B.speed,B.point_frame,Polar.polar (B.base hf),
    Polar.polar (B.base hg)] at hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
  unfold growth angular Polar.rate Polar.K Polar.H
  unfold wedge at hh
  nlinarith only [hh]

theorem act_d {q : Plane} (hd : HasDerivAt x q t) :
    HasDerivAt (fun t => act B.N (x t)) (act B.N q) t := by
  have h₁ : HasDerivAt (fun t => (x t).1) q.1 t := hd.fst
  have h₂ : HasDerivAt (fun t => (x t).2) q.2 t := hd.snd
  exact ((h₁.const_mul _).add (h₂.const_mul _)).prodMk ((h₁.const_mul _).add (h₂.const_mul _))

theorem rates (hf : Rotor f) (hz : Trajectory f z) (hw : 0 < (z t).2)
    (hx : 0 < B.X (affine (z t))) :
    let x := B.X ∘ affine ∘ z
    let r := B.u ∘ affine ∘ z
    HasDerivAt x ((z t).2*(x t*B.growth f (x t) (r t))) t ∧
      HasDerivAt r ((z t).2*B.angular f (x t) (r t)) t := by
  let a := B.X (affine (z t))
  let r := B.u (affine (z t))
  let g := B.F f
  have hd := B.act_d (hz.affine_rate hw.ne')
  rw [act_scale,←B.speed,B.view hx.ne',Polar.polar (B.base hf)] at hd
  have h₁ : HasDerivAt (B.X ∘ affine ∘ z) ((z t).2*(a*(Polar.A g r+a*Polar.P g r))) t := hd.fst
  have h₂ : HasDerivAt (B.Y ∘ affine ∘ z) ((z t).2*(a*(Polar.B g r+a*Polar.Q g r))) t := hd.snd
  have h₃ : B.Y (affine (z t)) = a*r := congrArg Prod.snd (B.view hx.ne')
  refine ⟨h₁,(h₂.div h₁ hx.ne').congr_deriv ?_⟩
  simp only [comp_apply,h₃]
  change (_*a-a*r*_)/a^2=(z t).2*Polar.rate g a r
  rw [div_eq_iff (pow_ne_zero _ (show a ≠ 0 from hx.ne'))]
  unfold Polar.rate Polar.K Polar.H
  ring

end Face
end Chambers.Wheel
