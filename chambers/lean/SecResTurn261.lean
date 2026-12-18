import SecResMeasure261

/-! Rotation preserving the zero saddle trace. Its
metric is determined by the saddle determinant and
the secant. The vertical response along the secant is
constant throughout this motion. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecPair.Resonant
open Chambers.Affine Node Node.Elliptic Wheel Gauge

def X (f : Coeff) := 2*f 1 / f 7
def Y (f : Coeff) := (X f*f 1-f 2-f 4)/f 7
def J (f : Coeff) (t : ℝ) := L (X f) (Y f) t
def F (f : Coeff) (t : ℝ) := leftPair f (J f t)
def velocity (f : Coeff) := Gauge.pace (X f) (Y f) (jac f 0)
def clear (f : Coeff) := 4*det f 0-tr f 0^2

theorem begin (f : Coeff) : F f 0=f := by rw [F,J,Gauge.unit,left_id]
theorem cont (f : Coeff) : Continuous (F f) := SaddleForm.left_cont continuous_const (by unfold J L;fun_prop)
theorem cont_clear : Continuous clear := by unfold clear tr det;fun_prop

variable {f : Coeff} (h : Resonant f) {t : ℝ}
include h

theorem definite : X f^2<4*Y f := by
  have ht := h.sole.2.2 _ h.other (by simp [peg])
  simp [det,peg,h.relations.1,h.relations.2.1,h.relations.2.2] at ht
  have hp := h.up
  unfold Y X
  field_simp
  linarith only [ht]

theorem static : Gauge.pace (X f) (Y f) (jac f (peg 1))=0 := by
  rw [h.pace]
  unfold Y;have hp:=h.up.ne';field_simp;ring

theorem rising : 0<velocity f := speed h.definite
  (by rw [trace_jac,determinant_jac];exact h.focus) (by simpa [jac] using h.up)

theorem tall (t : ℝ) : (F f t) 7=f 7 := by
  have he := congrArg (fun M : Matrix2 => M.1.2) (jac_left f (J f t) (0:Plane))
  simp [jac,compose,act,J,L] at he
  have hv : X f*f 7=2*f 1 := div_mul_cancel₀ _ h.up.ne'
  change _=f 7
  unfold F J L
  linear_combination he+t/2*hv

theorem stay (ht : 0≤t) (hc : 0≤clear (F f t)) : Resonant (F f t) := by
  have hd := Gauge.positive h.definite t
  have hn : 0<determinant (J f t) := hd
  have hs : Sole (F f t) := by
    refine ⟨by rw [F,SaddleForm.vel_left,h.sole.1,act_zero],?_,?_⟩
    · rw [F,SaddleForm.det_left];exact mul_pos hn h.sole.2.1
    intro p hp hv
    change p∈zeros (leftPair f (J f t)) at hp
    rw [left_zeros hn.ne'] at hp
    rw [F,SaddleForm.det_left];exact mul_neg_of_pos_of_neg hn (h.sole.2.2 p hp hv)
  have ho : vel (F f t) (peg 1)=0 := by rw [F,SaddleForm.vel_left,h.other,act_zero]
  have hz : tr (F f t) (peg 1)=0 := by
    rw [←trace_jac,F,jac_left,J,Gauge.mark,trace_jac,h.zero,h.static,mul_zero,add_zero]
  have hm : 0<tr (F f t) 0 := by
    rw [←trace_jac,F,jac_left,J,Gauge.mark,trace_jac]
    exact add_pos_of_pos_of_nonneg h.mark (mul_nonneg ht h.rising.le)
  exact ⟨hs,ho,hz,hm,sub_nonneg.mp hc,left_regular hn.ne' h.inf,(left_tag hn _).trans h.lead,
    (h.tall t).symm ▸ h.up,h.gap.left hn⟩

theorem terminates : ∃ t>0,clear (F f t)<0 := by
  have hd : 0<H (X f) (Y f) := by unfold H;linarith only [h.definite]
  let v := H (X f) (Y f)*tr f 0
  have hv : 0<v := mul_pos hd h.mark
  let t := velocity f/v
  have ht := div_pos h.rising hv
  refine ⟨t,ht,?_⟩
  by_contra! hn
  have hp := h.stay ht.le hn
  have he : 0<Gauge.pace (X f) (Y f) (jac (F f t) 0) := speed h.definite
    (by rw [trace_jac,determinant_jac];exact hp.focus) (by simpa [jac] using hp.up)
  rw [F,J,jac_left,boost,trace_jac,mul_assoc] at he
  change 0<velocity f-t*v at he
  rw [show t*v=velocity f from div_mul_cancel₀ _ hv.ne',sub_self] at he
  exact he.false

end Chambers.SecPair.Resonant
