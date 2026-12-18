import WheelNoLoop261
import EllipticNode261
import ClosedEvents261

/-! Rotate a counterclockwise occupied source to zero trace,
preserving a definite factor of the angular cubic. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Node.Elliptic
open Chambers.Affine Wheel
variable {f : Coeff} {a b t : ℝ}

def F (a b : ℝ) (f : Coeff) (t : ℝ) := leftPair f (M a b t)

theorem continuousF (a b : ℝ) (f : Coeff) : Continuous (F a b f) :=
  SaddleForm.left_cont continuous_const (by unfold M;fun_prop)

theorem start (a b : ℝ) (f : Coeff) : F a b f 0=f := by simp [F,unit,left_id]

theorem turn (hd : b^2<4*a) (ht : 0<t) : Turns f (F a b f t) := by
  intro p;rw [F,SaddleForm.vel_left]
  by_cases hv : vel f p = 0
  · exact .inl ⟨hv,by rw [hv,act_zero]⟩
  right;rw [wedge_flip,sign,neg_neg];exact mul_pos ht (Q_pos hd hv)

structure Launch (a b : ℝ) (f : Coeff) : Prop where
  definite : b^2 < 4*a
  factor : Factored f a b
  regular : f ∈ U
  source : Source f 0
  rotor : Rotor f
  one : (sizes f 0).2=1

def reachTime (a b : ℝ) (f : Coeff) := tr f 0 / (-rate a b (jac f 0))

namespace Launch
variable (h : Launch a b f)
include h

theorem occupied : Affine.occupied f 0 := occupied_iff.mpr (h.one.trans_ne one_ne_zero)
theorem focus : Focus (jac f 0) := by
  rw [Focus,trace_jac,determinant_jac];exact (occupied_focus h.occupied).2

theorem forward : 0 < (jac f 0).1.2 := by
  simpa [initial,act,wedge] using h.rotor.rot (1,0) (by simp)

theorem falls : rate a b (jac f 0)<0 :=
  neg_pos.mp (pos_of_mul_pos_right (rate_sign h.definite h.focus) h.forward.le)

theorem duration : 0 < reachTime a b f := div_pos h.source.2.2.1 (neg_pos.mpr h.falls)

theorem infinity (t : ℝ) : ¬badInfinity (F a b f t) ∧ angularTag (F a b f t)=1 :=
  roots h.factor h.definite (regular_of_mem h.regular) t

theorem lead (t : ℝ) : leadingTag (F a b f t)=leadingTag f := left_tag (detM_pos h.definite t) _

theorem value (t : ℝ) :
    tr (F a b f t) 0 = (t-reachTime a b f)*rate a b (jac f 0) := by
  rw [←trace_jac,F,jac_left,slope,trace_jac]
  have he : reachTime a b f * (-rate a b (jac f 0)) = tr f 0 := div_mul_cancel₀ _ (neg_pos.mpr h.falls).ne'
  linarith only [he]

theorem lower (ht : t < reachTime a b f) : Source (F a b f t) 0 := by
  apply h.source.left (detM_pos h.definite t)
  rw [←jac_left,trace_jac]
  change 0<tr (F a b f t) 0
  rw [h.value]
  exact mul_pos_of_neg_of_neg (sub_neg.mpr ht) h.falls

theorem at_end : tr (F a b f (reachTime a b f)) 0=0 := by rw [h.value,sub_self,zero_mul]

theorem determinant_pos (t : ℝ) : 0<det (F a b f t) 0 := by
  rw [F,SaddleForm.det_left];exact mul_pos (detM_pos h.definite t) h.source.2.1

theorem others (t : ℝ) (p : Plane) (hp : vel (F a b f t) p=0) (hn : p≠0) :
    det (F a b f t) p<0 := by
  rw [F,SaddleForm.det_left]
  have hh : p ∈ zeros (leftPair f (M a b t)) := hp
  rw [left_zeros (detM_pos h.definite t).ne'] at hh
  exact mul_neg_of_pos_of_neg (detM_pos h.definite t) (h.source.2.2.2 p hh hn)

theorem simple (t : ℝ) : SimpleZeros (F a b f t) := by
  intro p hp
  by_cases hn : p=0
  · rw [hn];exact (h.determinant_pos t).ne'
  exact (h.others _ _ hp hn).ne

theorem rotates (ht : t ∈ Icc 0 (reachTime a b f)) : Rotor (F a b f t) := by
  let g := F a b f t
  have ht' : 0≤tr g 0 := by rw [h.value];exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht.2) h.falls.le
  have hr : tr g 0 ≤ tr f 0 := by
    rw [←trace_jac g,show g=leftPair f (M a b t) from rfl,jac_left,slope,trace_jac]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.1 h.falls.le)
  have hd : det f 0 ≤ det g 0 := by
    rw [show g=leftPair f (M a b t) from rfl,SaddleForm.det_left,detM]
    exact le_mul_of_one_le_left h.source.2.1.le (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (D_pos h.definite).le))
  have hx : Focus (jac g 0) := by
    rw [Focus,trace_jac,determinant_jac]
    linarith only [pow_le_pow_left₀ ht' hr 2,(occupied_focus h.occupied).2,hd]
  have hv : rate a b (jac g 0)<0 := by
    rw [show g=leftPair f (M a b t) from rfl,jac_left,flow,trace_jac]
    exact (sub_le_self _ (mul_nonneg ht.1 (mul_pos (D_pos h.definite) h.source.2.2.1).le)).trans_lt h.falls
  have hf := pos_of_mul_pos_left (rate_sign h.definite hx) (neg_pos.mpr hv).le
  exact ⟨by rw [F,SaddleForm.vel_left,h.rotor.base,act_zero],fun _ hp => pos_of_mul_pos_right (hx.sign hp) hf.le⟩

theorem no_circuit (ht : t ∈ Ioc 0 (reachTime a b f)) : ¬circuit (F a b f t) := by
  intro hc
  obtain ⟨N⟩ := network_of_circuit hc
  have hi := (h.infinity t).1
  have hl : leadingTag (F a b f t) ≠ 2 := by
    rw [h.lead];have hh := h.source.tag (regular_of_mem h.regular);omega
  have hr := h.rotates ⟨ht.1.le,ht.2⟩
  have hd := h.determinant_pos t
  obtain ⟨p,K,hp,hfocus,hA,hs⟩ := anchored_network (N.interior hi hl) (h.simple t) hi hr.base hd
  have he : p=0 := by
    by_contra hn
    rw [Focus,trace_jac,determinant_jac] at hfocus
    nlinarith only [hfocus,h.others t p hp hn,sq_nonneg (tr (F a b f t) p)]
  subst p
  exact (turn h.definite ht.1).no_network h.rotor h.regular h.source.2.2.1 h.one (hA.guard hr hd) hs

end Launch
end Chambers.Node.Elliptic
