import SkiesLineOnline261

/-! Two aligned fields allow polynomial flux potentials
in reciprocal position and speed. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.LineBridge
open Chambers.Affine Chart Wheel
def X (p : Space) := p.2/Y p-1
def v (p : Space) := p.1.1*p.2/(Y p)^2
theorem cX {p : Space} (hp : Y p≠0) : ContinuousAt X p := by
  unfold X Y at *;fun_prop
theorem cv {p : Space} (hp : Y p≠0) : ContinuousAt v p := by
  unfold v Y at *;fun_prop (disch:=positivity)
namespace Model
variable (z : Model) {w : ℝ→Space} {t : ℝ} {p : Space} {S:Set Space}
def a := z.h-z.c
def b := 2*z.h-z.c
def force (x:ℝ) := x*(z.a+x*(z.b+z.h*x))
def run (p : Space) := z.force (X p)+z.d*(X p)*v p
theorem dX (ht : HasDerivAt w (compact z.F (w t)) t) (hy : Y (w t)≠0) :
    HasDerivAt (X ∘ w) (-Y (w t)*v (w t)) t := by
  have hs : HasDerivAt (fun t=>(w t).2) (compact z.F (w t)).2 t := ht.snd
  have hy' : HasDerivAt (fun t=>(w t).1.2) (compact z.F (w t)).1.2 t := ht.fst.snd
  apply ((hs.div hy' hy).sub_const 1).congr_deriv
  unfold v Y at *
  simp [compact,hom,F,Chart.rect]
  field_simp;ring
theorem dv (ht : HasDerivAt w (compact z.F (w t)) t) (hy : Y (w t)≠0) :
    HasDerivAt (v ∘ w) (Y (w t)*z.run (w t)) t := by
  have hs : HasDerivAt (fun t=>(w t).2) (compact z.F (w t)).2 t := ht.snd
  have hy' : HasDerivAt (fun t=>(w t).1.2) (compact z.F (w t)).1.2 t := ht.fst.snd
  have hx : HasDerivAt (fun t=>(w t).1.1) (compact z.F (w t)).1.1 t := ht.fst.fst
  apply ((hx.mul hs).div (hy'.pow 2) (pow_ne_zero _ hy)).congr_deriv
  unfold run force a b X v Y at *
  simp [compact,hom,F,Chart.rect]
  field_simp;ring

def base (x:ℝ) := -z.a*z.d+z.d*x^2
def rest (x:ℝ) := z.d*(-z.a^2*x^2/2-z.a*z.b*x^3/3+z.a*x^4/2+z.b*x^5/5-x^6/6)
def heat (p : Space) := z.b*(v p^3/3+z.base (X p)*v p^2/2+z.rest (X p))
def burn (p : Space) := z.b^2*Y p*X p^2*v p^2

theorem drest (ha : z.h= -1) (x:ℝ) : HasDerivAt z.rest (z.base x*z.force x) x := by
  have H (n:ℕ) := (hasDerivAt_id' x).pow n
  have h₂ := ((H 2).const_mul (-z.a^2)).div_const 2
  have h₃ := ((H 3).const_mul (z.a*z.b)).div_const 3
  have h₄ := ((H 4).const_mul z.a).div_const 2
  have h₅ := ((H 5).const_mul z.b).div_const 5
  have h₆ := (H 6).div_const 6
  apply (((((h₂.sub h₃).add h₄).add h₅).sub h₆).const_mul z.d).congr_deriv
  simp [base,force,ha];ring

theorem dheat (ha : z.h= -1) (hd : z.d^2=1) (ht : HasDerivAt w (compact z.F (w t)) t) (hy : Y (w t)≠0) :
    HasDerivAt (z.heat ∘ w) (z.burn (w t)) t := by
  have hx := z.dX ht hy
  have hv := z.dv ht hy
  have he := (z.drest ha (X (w t))).comp t hx
  have hh := (((hx.pow 2).const_mul z.d).const_add (-z.a*z.d)).mul (hv.pow 2)
  apply ((((hv.pow 3).div_const 3).add (hh.div_const 2)).add he |>.const_mul z.b).congr_deriv
  simp only [comp_apply,Pi.pow_apply]
  unfold burn run base force
  rw [ha]
  linear_combination z.b*Y (w t)*v (w t)^2*X (w t)*(X (w t)^2-z.a)*hd

theorem signed (ha : z.h= -1) (hd : z.d^2=1) (hu : upper S) : Charge z.F S z.heat z.burn := by
  refine ⟨fun p hp=>?_,fun _ _ hw ht=>z.dheat ha hd ht (hu _ hw).ne',fun p hp=>?_⟩
  · have hx := cX (hu p hp).ne'
    have hv := cv (hu p hp).ne'
    unfold heat rest base;fun_prop
  exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hu _ hp).le) (sq_nonneg _)) (sq_nonneg _)
theorem excludes (ha : z.h= -1) (hd : z.d^2=1) (hb : z.b≠0) (hu : upper S) (hr : Ribbon z.F mark S) : False := by
  obtain ⟨p,hp,hs,hx,hy⟩ := witness hr hu
  have hY : 0<Y p := hu p hp
  have hX : 0<X p := sub_pos.mpr ((one_lt_div hY).mpr hy)
  have hv : 0<v p := div_pos (mul_pos hx hs) (sq_pos_of_pos hY)
  have he := (z.signed ha hd hu).ribbon hr hp
  exact (mul_pos (mul_pos (mul_pos (sq_pos_of_ne_zero hb) hY) (sq_pos_of_pos hX)) (sq_pos_of_pos hv)).ne' he
end Model
end Chambers.Skies.Median.LineBridge