import SctGerm261
import SecWeak261
import NodalRegular261

/-! Secant coordinates for a signed weak focus. The middle
    angular root is the unique saddle direction. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct
open Chambers.Affine Node
open Node.Elliptic (Sole)

abbrev Base := (Plane×Plane)×ℝ
namespace Base
variable (P : Base)
def a := P.1.1.1
def b := P.1.1.2
def h := P.1.2.1
def d := P.1.2.2
def z := P.2
def cubic (s : ℝ) := s^3-P.d*s^2+(1+P.b-P.a)*s+(P.h-P.d)
def w := P.z^2-P.d*P.z+P.b
def k := P.a-1+P.d*P.z-2*P.z^2
def first := SecWeak.ell P.a P.b P.h P.d
def W := SecWeak.S P.a P.b (-P.h) (-P.d)

structure Valid : Prop where
  gap : SecWeak.Gap P.a P.b (-P.h)
  zero : P.cubic P.z=0
  middle : P.w<P.k
  pos : 0<P.z

def B (e t : ℝ) : Matrix2 := ((1-t*P.z,-t),(t*(P.z^2+e),1+t*P.z))
def F (e t : ℝ) := leftPair P.W (P.B e t)
def C (e : ℝ) := Real.sqrt (4*P.z^2+(P.z^2+e-1)^2)
def stop (e : ℝ) := 2/P.C e

theorem start (e : ℝ) : P.F e 0=P.W := by simp [F,B,show (((1,0),(0,1)):Matrix2)=Id2 from rfl,left_id]
theorem value : Hopf.first P.W 0=P.first := by
  rw [W,SecWeak.first];unfold first SecWeak.ell;ring
theorem normB (e t : ℝ) : determinant (P.B e t)=1+t^2*e := by
  unfold B determinant wedge;ring
theorem origin (e t : ℝ) : vel (P.F e t) 0=0 := by
  rw [F,SaddleForm.vel_left,W,(SecWeak.origin ..).1,act_zero]
theorem mark (e t : ℝ) : tr (P.F e t) 0=t*(P.z^2+e+1) := by
  rw [←trace_jac,F,jac_left]
  simp [W,SecWeak.S,B,jac,trace,compose,act];ring
theorem saddle (e t : ℝ) : vel (P.F e t) (Wheel.peg 1)=0 := by
  rw [F,SaddleForm.vel_left,W,Wheel.peg,(SecWeak.other ..).1,act_zero]
theorem flow (e t : ℝ) : tr (P.F e t) (Wheel.peg 1)=P.d+t*(1+P.k+P.z^2-e) := by
  rw [←trace_jac,F,jac_left]
  simp [W,SecWeak.S,Wheel.peg,B,jac,trace,compose,act,k];ring
theorem radius (e : ℝ) : (P.C e)^2=4*P.z^2+(P.z^2+e-1)^2 := Real.sq_sqrt (by positivity)
theorem test (e t : ℝ) : 4*det (P.F e t) 0-tr (P.F e t) 0^2=4-(t*P.C e)^2 := by
  rw [mark,F,SaddleForm.det_left,W,(SecWeak.origin ..).2.2,normB]
  linear_combination t^2*(P.radius e)
theorem turns (e s t : ℝ) (p : Plane) :
    wedge (act (P.B e t) p) (act (P.B e s) p)=(t-s)*((p.1-P.z*p.2)^2+e*p.2^2) := by
  unfold B wedge act;ring

theorem contW : Continuous W := by
  unfold W a b h d;apply SecWeak.continuousS <;> fun_prop
theorem contF : Continuous (fun v : Base×Plane => v.1.F v.2.1 v.2.2) :=
  SaddleForm.left_cont (contW.comp continuous_fst) (by unfold B z;fun_prop)
theorem continuousF (e : ℝ) : Continuous (P.F e) :=
  SaddleForm.left_cont continuous_const (by unfold B;fun_prop)

variable {P} {e s t : ℝ}
theorem norm (P : Base) (he : 0≤e) (t : ℝ) : 0<determinant (P.B e t) := by rw [normB];positivity
theorem rising (P : Base) (he : 0<e) (ht : s<t) : Wheel.Turns (P.F e t) (P.F e s) := by
  intro p
  simp only [F,SaddleForm.vel_left]
  by_cases hn : vel P.W p=0
  · exact .inl (by rw [hn,act_zero,act_zero];exact ⟨rfl,rfl⟩)
  right
  rw [turns]
  apply mul_pos (sub_pos.mpr ht)
  by_cases h : (vel P.W p).2=0
  · have hk : (vel P.W p).1≠0 := fun e => hn (Prod.ext e h)
    simpa [h] using sq_pos_of_ne_zero hk
  positivity

namespace Valid
variable (v : P.Valid)
include v

theorem width : 0<P.w := by
  have h := v.gap.pos (p:=(P.z,1)) (by simp)
  have he : SecWeak.D P.a P.b (-P.h) (P.z,1)=(1+P.z^2)*P.w := by
    have hv := v.zero
    unfold cubic at hv
    unfold SecWeak.D w
    linear_combination -P.z*hv
  exact pos_of_mul_pos_right (he ▸ h) (by positivity)
theorem slope : 0<P.k := v.width.trans v.middle
theorem length (e : ℝ) : 0<P.C e := by unfold C;have h:=v.pos;positivity
theorem size (e : ℝ) : 0<P.stop e := div_pos two_pos (v.length e)

theorem sole (he : 0≤e) (t : ℝ) : Sole (P.F e t) := by
  have h := v.gap.sole (-P.d)
  have hd := P.norm he t
  refine ⟨P.origin _ _,?_,?_⟩
  · rw [F,SaddleForm.det_left];exact mul_pos hd h.2.1
  intro p hp hn
  have hp : p∈zeros (leftPair P.W (P.B e t)) := hp
  rw [left_zeros hd.ne'] at hp
  rw [F,SaddleForm.det_left];exact mul_neg_of_pos_of_neg hd (h.2.2 p hp hn)

theorem leading (he : 0≤e) (t : ℝ) : leadingTag (P.F e t)=0 :=
  (left_tag (P.norm he t) _).trans (v.gap.nodal _)

theorem rotor (ht : t∈Ico 0 (P.stop e)) : Wheel.Rotor (P.F e t) := by
  have h := (lt_div_iff₀ (v.length e)).mp ht.2
  have hf : Focus (jac (P.F e t) 0) := by
    rw [Focus,trace_jac,determinant_jac,←sub_pos,P.test]
    nlinarith only [h,mul_nonneg ht.1 (v.length e).le]
  have hv : 0<(jac (P.F e t) 0).1.2 := by
    rw [F,jac_left]
    simp [B,W,SecWeak.S,act,jac,compose]
    linarith only [mul_nonneg ht.1 v.pos.le]
  exact ⟨P.origin _ _,fun _ hp => pos_of_mul_pos_right (hf.sign hp) hv.le⟩

theorem nodal (he : 0≤e) : Nonfocal (P.F e (P.stop e)) := by
  intro p hp
  by_cases hn : p=0
  · subst p
    have h := P.test e (P.stop e)
    rw [show P.stop e*P.C e=2 from div_mul_cancel₀ _ (v.length e).ne'] at h
    linarith only [h]
  linarith only [(v.sole he _).2.2 _ hp hn,sq_nonneg (tr (P.F e (P.stop e)) p)]

end Valid
end Base
end Chambers.Sct
