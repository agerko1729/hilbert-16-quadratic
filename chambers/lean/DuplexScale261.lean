import ShiftClean261

/-! Dimensionless secant coordinates at a weak focus. The two
positive parameters v and k retain time and ordinate scales. -/
open Set
noncomputable section
namespace Chambers.Twin.Branch
open Chambers.Affine
variable (v k A h d V : ℝ)

def P : Pair := ⟨v*k^2*A,v,1-2/A,k*h/A,-v*k*d,v*k^2*V⟩
def F : Coeff := (P v k A h d V).form (v*k*d)
def L := d*(1+V)+(2*V-A)*h

theorem trace₁ : tr (F v k A h d V) (1,0)=0 := by simp [F,Pair.rate,P]
theorem trace₂ : tr (F v k A h d V) (-1,0)=2*v*k*d := by simp [F,Pair.rate,P];ring

variable {v k A h d V}
theorem area (hA : A≠0) : det (F v k A h d V) (1,0)=(2*v*k)^2 := by
  simp [F,Pair.index,P];field_simp

theorem good (hv : 0<v) (hk : 0<k) (hA : 1<A) : (P v k A h d V).Good := by
  have hu := (zero_lt_one.trans hA)
  have h₁ : 0<2/A := by positivity
  have h₂ : 2/A<2 := by rw [div_lt_iff₀ hu];linarith only [hA]
  exact ⟨mul_pos (mul_pos hv (sq_pos_of_pos hk)) hu,hv,
    show (1-2/A)^2<1 by nlinarith only [mul_pos h₁ (sub_pos.mpr h₂)]⟩

open FourCycles.Focus.General (mode frame original poly wave back K R)
open FourCycles.Confinement (freq)
theorem modal (hv : 0<v) (hk : 0<k) (hA : A≠0) :
    mode (field (F v k A h d V)) (1,0) = ⟨0,-(v*k)*A,v*k*h,v*k,-(v*k)*d,v*k*V⟩ := by
  let f := field (F v k A h d V)
  have hh : freq f (1,0)=2*v*k := by
    rw [freq,field_det,area hA,Real.sqrt_sq (by positivity)]
  have hr : R f (1,0)=0 := by simp [R,f,field,F,Pair.form,FourCycles.Poly.dx]
  have hb : K f (1,0)=k := by
    rw [K,hh]
    simp [f,field,F,Pair.form,P,FourCycles.Poly.dx]
    field_simp
  change mode f (1,0)=_
  unfold mode
  simp only [poly,wave,back,FourCycles.Focus.General.frame,hr,hb]
  simp [original,f,field,F,Pair.form,P]
  field_simp;ring_nf;simp

theorem first (hv : 0<v) (hk : 0<k) (hA : A≠0) :
    Hopf.first (F v k A h d V) (1,0) = (v*k)^2*L A h d V := by
  rw [Hopf.first,modal hv hk hA,FourCycles.Focus.General.D4_formula]
  unfold L;ring

def wall (v k A m r u : ℝ) : Coeff := F v k A (r*u) (2*m+r) (u-A+2*m*r)
def sign (A m r u : ℝ) := L A (r*u) (2*m+r) (u-A+2*m*r)
variable {r u m : ℝ}

theorem discriminant (hA : A≠0) :
    delta (wall v k A m r u)=4*v^4*k^6*(m^2-u)*(r^2-2*m*r+u)^2 := by
  simp [delta,Binary.delta,wall,F,Pair.form,P]
  field_simp;ring

theorem transverse (hA : A≠0) :
    (P v k A (r*u) (2*m+r) (u-A+2*m*r)).cross*A^2 =
      v*k^2*(u-A)*(u*r^2-2*A*m*r+A^2) := by
  simp [P,Pair.cross];field_simp;ring

structure Range (A m r u : ℝ) : Prop where
  width : 1<A
  scale : A<u
  roots : m^2<u
  other : 0<2*m+r
  first : sign A m r u<0

theorem Range.skew (w : Range A m r u) : r ≠ 0 := by
  intro hr; subst r
  have h := w.first
  simp [sign,L] at h
  linarith only [h,mul_pos w.other (show 0<1+(u-A) by linarith only [w.scale])]

theorem Range.neg (w : Range A m r u) (hv : 0<v) (hk : 0<k) :
    delta (wall v k A m r u)<0 := by
  have hs : 0<r^2-2*m*r+u := by nlinarith only [sq_nonneg (r-m),w.roots]
  rw [discriminant (zero_lt_one.trans w.width).ne']
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr w.roots)) (sq_pos_of_pos hs)

theorem Range.full (w : Range A m r u) (hv : 0<v) (hk : 0<k) :
    (P v k A (r*u) (2*m+r) (u-A+2*m*r)).RailData := by
  have hA := (zero_lt_one.trans w.width).ne'
  refine ⟨good hv hk w.width,?_,?_,?_⟩
  · exact div_ne_zero (mul_ne_zero hk.ne' (mul_ne_zero w.skew ((zero_lt_one.trans w.width).trans w.scale).ne')) hA
  · have he : 0<u*r^2-2*A*m*r+A^2 := by
      nlinarith only [sq_nonneg (m*r-A),mul_pos (sub_pos.mpr w.roots) (sq_pos_of_ne_zero w.skew)]
    apply pos_of_mul_pos_left _ (sq_nonneg A)
    rw [transverse hA];exact mul_pos (mul_pos (mul_pos hv (sq_pos_of_pos hk)) (sub_pos.mpr w.scale)) he
  exact ((Pair.delta_eq _ (v*k*(2*m+r)) 0).trans_ne (w.neg hv hk).ne)

end Chambers.Twin.Branch