import SctResLift261

/-! Inverse charts on the transversal of zero saddle trace. -/
open Set
noncomputable section
namespace Chambers.Sct.Base
open Chambers.Affine
open Wheel (peg)
variable (P : Base)
def dilation (t : ℝ) := 1+t*P.z
def onset (t : ℝ) := -t*(1+P.z^2)
def toR (t : ℝ) : Base :=
  (((P.a,P.dilation t*P.w-P.z^2+P.onset t*P.z),
    (P.onset t+P.z*(P.a-1-P.dilation t*P.w),P.onset t)),P.z)
def D (t : ℝ) : Matrix2 := ((P.dilation t,0),(0,1))
theorem to_width (t : ℝ) : (P.toR t).w=P.dilation t*P.w := by
  unfold toR w z b d;ring
theorem to_zero (t : ℝ) : (P.toR t).cubic (P.toR t).z=0 := by unfold cubic toR z a b d h;ring
theorem to_time (t : ℝ) : (P.toR t).elapsed=t := by
  change -P.onset t/(1+P.z^2)=t
  unfold onset;field_simp
theorem to_size (t : ℝ) : (P.toR t).sizeR=P.dilation t := by rw [sizeR,P.to_time];rfl
theorem to_shear (t : ℝ) : Pushes P.A 0 (P.toR t).R (P.toR t).V := by
  let Q := P.toR t
  have he : Q.cubic P.z=0 := P.to_zero t
  apply Binest.push_vel P.detA.ne'
  intro p
  change vel Q.V (act P.A p+0)=act P.A (vel Q.R p)
  rw [add_zero]
  unfold cubic at he
  apply Prod.ext <;> simp [V,R,rate,e,A,k,w,act,vel,hom,show Q.z=P.z from rfl]
  · ring
  linear_combination -p.2^2*he

variable {P Q : Base} {t : ℝ}

theorem coordinates (hu : P.cubic P.z=0) (hv : Q.cubic Q.z=0) (hz : P.z=Q.z) (hd : P.d=Q.d)
    (hw : P.w=Q.w) (hk : P.k=Q.k) : P=Q := by
  unfold k at hk;unfold w at hw
  rw [hz,hd] at hk hw
  have ha : P.a=Q.a := by linarith only [hk]
  have hb : P.b=Q.b := by linarith only [hw]
  unfold cubic at hu hv
  rw [hz,hd,ha,hb] at hu
  have hh : P.h=Q.h := by linarith only [hu,hv]
  exact Prod.ext (Prod.ext (Prod.ext ha hb) (Prod.ext hh hd)) hz

theorem Resonant.end_eq (hr : P.Resonant) (hz : P.d=0) : P.fromR=P := by
  have he : P.elapsed=0 := by simp [elapsed,hz]
  have hu : P.sizeR=1 := by simp [sizeR,he]
  obtain ⟨hw,hk⟩ := hr.widths
  rw [hu,mul_one] at hw hk
  exact coordinates hr.lifted.zero hr.zero hr.middle_eq (by simp [hr.relation,he,hz]) hw hk

structure Crossed (P : Base) (t : ℝ) : Prop where
  base : P.Valid
  active : t∈Ioo 0 (P.stop 0)
  equal : tr (P.F 0 t) (peg 1)=0

namespace Crossed
variable (v : Crossed P t)
include v

theorem size : 0<P.dilation t := by unfold dilation;have := v.base.pos;have:=v.active.1;positivity
theorem time : P.onset t<0 := by
  unfold onset;exact mul_neg_of_neg_of_pos (neg_neg_of_pos v.active.1) (by positivity)
theorem on : P.onset t=P.d+t*P.k := by
  have he := v.equal
  rw [flow] at he
  unfold onset;linarith only [he]
theorem slope : (P.toR t).k=P.dilation t*P.k := by
  change P.a-1+P.onset t*P.z-2*P.z^2=P.dilation t*P.k
  rw [v.on];unfold dilation k;ring

theorem direct : 0<determinant (P.D t) := by simpa [D,determinant,wedge] using v.size
theorem stretch : Pushes (P.D t) 0 (P.toR t).V (P.prepared t) := by
  apply Binest.push_vel v.direct.ne'
  intro p
  simp only [V,rate,prepared,P.to_width,v.slope,show (P.toR t).d=P.onset t from rfl,
    show (P.toR t).z=P.z from rfl]
  have h:=v.on;unfold onset at h
  apply Prod.ext <;> simp [D,dilation,onset,act,vel,hom]
  · linear_combination -(1+t*P.z)*p.1*p.2*h
  ring

theorem push :
    Pushes (compose (inv P.A) (compose (P.D t) P.A)) 0 (P.toR t).R (P.F 0 t) := by
  simpa only [act_zero,neg_zero,add_zero] using ((P.to_shear t).comp v.stretch).comp (v.base.shears t).inverse

theorem aligned : (P.toR t).Resonant := by
  let M := compose (inv P.A) (compose (P.D t) P.A)
  have hp := v.push
  have hi := (v.base.sector v.active.1.le).infty.1
  have hq := v.base.sole le_rfl t
  obtain ⟨_,_,_,hh⟩ := hq.companion hi (v.base.leading le_rfl t)
  have he := (hh _ (P.saddle 0 t)).resolve_left (by simp [peg])
  rw [←he] at hh
  have hm : act M (peg 1)=peg 1 := by
    unfold M;rw [act_comp,act_comp,show act (P.D t) (act P.A (peg 1))=act P.A (peg 1) by
      rw [P.pegA];simp [D,act],inv_act _ _ P.detA.ne']
  have ha : ∀ p, vel (P.toR t).R p=0→p.2=0 := by
    intro p hz
    have hu : vel (P.F 0 t) (act M p)=0 := by simpa [M,hz,act_zero] using hp.forward p
    rcases hh _ hu with hu|hu
    · rw [←inv_act M p hp.nonsingular,hu,act_zero];rfl
    rw [←inv_act M p hp.nonsingular,hu,←hm,inv_act _ _ hp.nonsingular];rfl
  refine ⟨(P.toR t).gapR v.base.gap.1 (lead_push hp.inverse (leading_of_good_infinity hi)) ha,
    P.to_zero _,?_,v.base.pos,v.time.le,?_⟩
  · rw [P.to_width,v.slope];exact mul_lt_mul_of_pos_left v.base.middle v.size
  have hv := (lt_div_iff₀ (v.base.length 0)).mp v.active.2
  have hc : P.C 0=1+P.z^2 := by
    nlinarith only [P.radius 0,v.base.length 0,sq_nonneg P.z]
  change -2<P.onset t
  rw [hc] at hv
  unfold onset;linarith only [hv]

theorem invert : (P.toR t).fromR=P := by
  have h := v.aligned
  have hz : (P.toR t).fromR.z=P.z := h.middle_eq
  have he := h.relation
  obtain ⟨hw,hk⟩ := h.widths
  rw [P.to_size,P.to_width,mul_comm (P.dilation t)] at hw
  rw [P.to_size,v.slope,mul_comm (P.dilation t)] at hk
  have hw := mul_right_cancel₀ v.size.ne' hw
  have hk := mul_right_cancel₀ v.size.ne' hk
  rw [P.to_time,hk,show (P.toR t).z=P.z from rfl] at he
  have hf := v.equal
  rw [flow] at hf
  exact coordinates h.lifted.zero v.base.zero hz (by linarith only [he,hf]) hw hk

end Crossed
end Chambers.Sct.Base
