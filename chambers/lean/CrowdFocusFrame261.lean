import CrowdArrival261
import SecSlopePair261
/-! Secant coordinates for the sector of degree two. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open SecPair.Base
variable {P : SecPair.Base}

structure Lobe (P : SecPair.Base) : Prop where
  definite : P.x^2<4*P.u
  peg : 0<P.a
  radial : P.a<1-P.u

def W₀ (P : SecPair.Base) := 1-P.a-P.u
def arm (P : SecPair.Base) := 1-P.a
def cross (P : SecPair.Base) := arm P ^ 2-P.x*P.r*arm P+P.u*P.r^2
def make (x u r A : ℝ) : SecPair.Base := ((x,u),(r,A+u+x*r-1))
theorem make_a (x u r A : ℝ) : (make x u r A).a=A := by
  unfold make a SecWeak.A SecPair.Base.x SecPair.Base.u SecPair.Base.r v;ring
theorem make_self (P : SecPair.Base) : make P.x P.u P.r P.a=P := by
  ext <;> simp [make,a,x,u,r,v,SecWeak.A];ring

theorem angular_lobe (h : P.x^2<4*P.u) : delta P.W<0 := by
  rw [P.form]
  exact SecWeak.angular (by rwa [neg_sq]) _ _

theorem res_eq (P : SecPair.Base) : leadResultant P.W= -W₀ P * cross P := by
  simp [leadResultant,Binary.resultant,W,SecWeak.S,a,SecPair.Base.h,d,SecWeak.H,SecWeak.A,W₀,cross,arm];ring

theorem cross_nonneg (h : P.x^2<4*P.u) : 0≤cross P := by
  unfold cross
  nlinarith only [sq_nonneg (2*arm P-P.x*P.r),mul_nonneg (sub_nonneg.mpr h.le) (sq_nonneg P.r)]

theorem lobe_of (h : P.x^2<4*P.u) (ha : 0<P.a) (hl : leadingTag P.W=2) : Lobe P := by
  have he : leadResultant P.W<0 := (Binary.positiveClass_iff.mp hl).1
  rw [res_eq] at he
  have hk := neg_of_mul_neg_left he (cross_nonneg h)
  exact ⟨h,ha,by unfold W₀ at hk;linarith only [hk]⟩

namespace Lobe
variable (h : Lobe P)
include h
theorem up : 0<P.u := by linarith only [h.definite,sq_nonneg P.x]
theorem wp : 0<W₀ P := by unfold W₀;linarith only [h.radial]
theorem ap : 0<arm P := by unfold arm;linarith only [h.radial,h.up]
theorem cp : 0<cross P := by
  unfold cross
  by_cases hr : P.r=0
  · simpa [hr] using sq_pos_of_pos h.ap
  nlinarith only [sq_nonneg (2*arm P-P.x*P.r),mul_pos (sub_pos.mpr h.definite) (sq_pos_of_ne_zero hr)]
theorem sign : leadResultant P.W<0 := by rw [res_eq];exact mul_neg_of_neg_of_pos (neg_neg_of_pos h.wp) h.cp
theorem lead : leadingTag P.W=2 := by
  apply Binary.positiveClass_iff.mpr
  refine ⟨h.sign,?_⟩
  have hs := h.sign
  apply pos_of_mul_pos_left (b:=arm P) _ h.ap.le
  simp [leadResultant,Binary.resultant,Binary.orient,W,SecWeak.S,arm] at hs ⊢
  linarith only [hs,sq_nonneg (P.h-P.d),sq_nonneg (1-P.a)]
theorem inf : ¬badInfinity P.W :=
  infinity_regular ((leading_polynomial _).mpr (.inl h.sign.ne)) (angular_lobe h.definite).ne
theorem dir : angularTag P.W=1 := ite_eq_right (angular_lobe h.definite).not_gt
end Lobe

theorem root {a b h d : ℝ} (ha : 0<a) (he : delta (SecWeak.S a b h d)<0)
    (hl : leadingTag (SecWeak.S a b h d)=2) :
    ∃ P : SecPair.Base,Lobe P ∧ P.W=SecWeak.S a b h d := by
  obtain ⟨r,hr⟩ := Binary.real_root (a:=1) (b:= -d) (c:=1+b-a) (d:=h-d) one_ne_zero
  let x := d-r
  let u := 1+b-a-x*r
  let P : SecPair.Base := ((-x,u),(-r,b))
  have h₁ : -P.d=d := by unfold P SecPair.Base.d SecPair.Base.x SecPair.Base.r x;ring
  have h₂ : P.a=a := by unfold P SecPair.Base.a SecPair.Base.x SecPair.Base.u SecPair.Base.r SecPair.Base.v SecWeak.A u;ring
  have h₃ : -P.h=h := by
    unfold P SecPair.Base.h SecPair.Base.x SecPair.Base.u SecPair.Base.r SecWeak.H u x
    unfold Binary.cubic at hr
    linear_combination -hr
  have hw : P.W=SecWeak.S a b h d := by rw [W,h₂,h₃,h₁];rfl
  rw [←hw,P.form,SecWeak.discriminant,neg_sq] at he
  exact ⟨P,lobe_of (sub_neg.mp (neg_of_mul_neg_left he (sq_nonneg _))) (h₂.symm ▸ ha) (hw.symm ▸ hl),hw⟩
end Chambers.Fence.Crowd
