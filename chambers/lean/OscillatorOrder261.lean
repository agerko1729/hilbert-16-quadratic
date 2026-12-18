import Oscillator261

/-! Transfer the quadratic oscillator certificates to an arbitrary
marked equilibrium with zero trace and positive determinant. The
linear frame fixes the signed horizontal axis. -/
open Set Function
noncomputable section
namespace FourCycles.Focus.General
open FourCycles.Confinement
variable {F : Field} {a : Plane} (h : ZeroTrace F a)

def R (F : Field) (a : Plane) := -(F.X.dx a)/(F.Y.dx a)
def K (F : Field) (a : Plane) := freq F a/(F.Y.dx a)
def frame (F : Field) (a z : Plane) := (z.1+R F a*z.2,K F a*z.2)
def back (F : Field) (a z : Plane) := (z.1-R F a/K F a*z.2,z.2/K F a)

include h in
theorem invert (z : Plane) : back F a (frame F a z) = z := by
  have hk : K F a ≠ 0 := div_ne_zero h.wpos.ne' h.ynz
  ext <;> simp [frame,back,hk]
  field_simp
  ring

def original (F : Field) : Quad := ⟨F.X.xx,F.X.xy,F.X.yy,F.Y.xx,F.Y.xy,F.Y.yy⟩

def poly (F : Field) (a z : Plane) := frame F a (wave (original F) (back F a z))

def mode (F : Field) (a : Plane) : Quad :=
  let u := poly F a (1,0)
  let w := poly F a (0,1)
  let v := poly F a (1,1) - u - w
  ⟨u.1,v.1,w.1,u.2,v.2,w.2⟩

theorem mode_spec (F : Field) (a z : Plane) : wave (mode F a) z = poly F a z := by
  ext <;> simp [mode,poly,frame,back,wave] <;> ring

theorem linear_frame (F : Field) (a z u : Plane) (r : ℝ) :
    frame F a (z+r • u) = frame F a z + r • frame F a u := by
  ext <;> simp [frame] <;> ring

theorem split (F : Field) (a z : Plane) (r : ℝ) :
    (zoom F a r).eval z = Retention.jac F a z + r • wave (original F) z := by
  ext <;> simp [Field.eval,Poly.eval,zoom,dilatePoly,Retention.jac,wave,original] <;> ring

include h in
theorem quarter (z : Plane) :
    frame F a (Retention.jac F a z) = freq F a • rot (frame F a z) := by
  have ht := h.trace
  unfold Field.trace at ht
  have he : F.Y.dy a = -F.X.dx a := by linarith
  have hh := h.wsq
  unfold Field.det at hh
  rw [he] at hh
  ext <;> simp [frame,R,K,rot,Retention.jac,he] <;> field_simp [h.ynz]
  · linear_combination z.2*hh

include h in
theorem velocity (z : Plane) (r : ℝ) :
    frame F a ((zoom F a r).eval z) =
      freq F a • (rot (frame F a z) + (r/freq F a) • wave (mode F a) (frame F a z)) := by
  rw [mode_spec,poly,invert h,split,linear_frame,quarter h,smul_add,smul_smul,
    mul_div_cancel₀ _ h.wpos.ne']

include h in
theorem circle (t : ℝ) : sq (frame F a (spin F a (1,0) t)) = 1 := by
  have he : frame F a (spin F a (1,0) t) =
      (Real.cos (freq F a*t),Real.sin (freq F a*t)) := by
    ext <;> simp [spin,Retention.jac,frame,R,K] <;> field_simp [h.ynz,h.wpos.ne']
    ring
  rw [he]
  exact Real.cos_sq_add_sin_sq _

def order {n : ℕ} {c : Coeff} {d : ℝ}
    (J : Form (mode F a) n c d) (hd : d ≠ 0) : LyapOrder F a (n-2) where
  E r z := J.E (r/freq F a) (frame F a z)
  K u := J.K (u.1/freq F a,u.2)
  C u := freq F a / freq F a^(n-2) * (d*sq (frame F a u.2)^(n/2) +
    (u.1/freq F a)*dir n c (frame F a u.2) (wave (mode F a) (frame F a u.2)))
  c := freq F a / freq F a^(n-2) * d
  nz := mul_ne_zero (div_ne_zero h.wpos.ne' (pow_ne_zero _ h.wpos.ne')) hd
  pos := by simp [J.k0]
  contC := by unfold dir sq wave frame; fun_prop
  contK := J.contK.comp ((continuous_fst.div_const _).prodMk continuous_snd)
  ends r x := by simpa [frame] using J.ends (r/freq F a) x
  ref t := by simp [circle h]
  rate r t z hz := by
    have hx : HasDerivAt (fun t => (z t).1) ((zoom F a r).eval (z t)).1 t := hz.fst
    have hy : HasDerivAt (fun t => (z t).2) ((zoom F a r).eval (z t)).2 t := hz.snd
    have ht : HasDerivAt (fun t => frame F a (z t)) (frame F a ((zoom F a r).eval (z t))) t :=
      (hx.fun_add (hy.const_mul _)).prodMk (hy.const_mul _)
    rw [velocity h] at ht
    convert! J.rate (freq F a) (r/freq F a) ht using 1
    rw [div_pow]
    ring

end FourCycles.Focus.General
