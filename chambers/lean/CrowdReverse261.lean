import CrowdAfloat261

open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Node.Elliptic (F M reachTime detM_pos rate_sign D_pos)
variable {f : Coeff} {a b t : ℝ} {s z : Plane}

def Offshore (a : ℝ) (f : Coeff) (s : Plane) := depth a f s<0 ∧ 0<depth a f 0 ∧ 0<(seen a f).g

theorem rotor_raw {M : Matrix2} {u : Plane} {p : Offset.Raw} (k : Pushes M u f p.make)
    (hk : 0<determinant M) (ha : Tests.At f 0) (hm : 0<(act M 0+u).2) : Wheel.Rotor f := by
  have hc := ha.push k
  let q := act M 0+u
  have hx : Node.Focus (jac p.make q) := by rw [Node.Focus,trace_jac,determinant_jac];exact focal hc
  have hy : 0<(jac p.make q).1.2 := by
    rw [show (jac p.make q).1.2=q.2 by simp [jac,Offset.Raw.make]]
    exact hm
  refine ⟨ha.zero,?_⟩
  intro v hv
  have he := pos_of_mul_pos_right (hx.sign (k.act_ne hv)) hy.le
  change 0<wedge (act M v) (act (jac p.make (act M 0+u)) (act M v)) at he
  rw [←act_comp (jac _ _) _ v,k.derivative,act_comp,act_wedge] at he
  exact pos_of_mul_pos_right he hk.le

theorem TurnBase.rotor (h : TurnBase f a b) (ha : Tests.At f 0) (hm : 0<depth a f 0) : Wheel.Rotor f :=
  rotor_raw h.push h.direct ha hm

namespace Venture
variable (h : Venture a b f s)
include h
theorem afloat (ht : t≤0) (he : Offshore a (F a b f t) s) : Afloat (F a b f t) 0 := by
  let v := h.base t
  have k := v.push
  have hz := (h.fixed t _).mpr h.rotor.base
  have hs := (h.fixed t _).mpr h.station
  have hd := (h.det_now t s).trans_lt (mul_neg_of_pos_of_neg (detM_pos h.pos t) h.saddle)
  apply Afloat.pull k
  apply high_afloat (v.model.oval he.2.2) (Wheel.simple_push k (h.simple t)) ((h.filled t).push k)
    _ he.2.1 ((h.lower (ht.trans_lt h.duration)).trans_eq (k.eigenvalues 0).1.symm)
    _ ((k.eigenvalues s).2.trans_lt hd) he.1
  · rw [imageAt,k.forward,hz,act_zero]
  rw [k.forward,hs,act_zero]

theorem outward (ht : t≤0) (he : Offshore a (F a b f t) s) : 0<Network.sense (F a b f t) 0 := by
  have hv := (h.base t).rotor (h.afloat ht he).active he.2.1
  simpa [Network.sense,Wheel.initial,act,wedge] using hv.rot (1,0) (by simp)

theorem worse (ht : t≤0) (ho : ∀v∈Icc t 0,Offshore a (F a b f v) s) (hne : z≠0)
    (hz : vel f z=0) (hd : 0<det f z) (hp : tr f z<0) : tr (F a b f t) z<0 := by
  by_contra! hr
  have hc : Continuous (fun u=>tr (F a b f u) z) := by simp_rw [h.tr_now];fun_prop
  have he : tr (F a b f 0) z≤0 := by rw [Node.Elliptic.start];exact hp.le
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc' ht hc.continuousOn ⟨he,hr⟩
  let g := F a b f v
  change tr g z=0 at he
  have hd' : 0<det g z := by rw [h.det_now];exact mul_pos (detM_pos h.pos v) hd
  have hf : tr g z^2<4*det g z := by rw [he];linarith only [hd']
  have hf' : Node.Focus (jac g z) := by rwa [Node.Focus,trace_jac,determinant_jac]
  have ha := (h.afloat hv.2 (ho _ hv)).active
  have hy := Sense.opposite ha.zero ((h.fixed v z).mpr hz) hne (focal ha) hf
  have hu := h.outward hv.2 (ho _ hv)
  have hx : (jac g z).1.2<0 := neg_of_mul_neg_right hy hu.le
  have hrate := neg_of_mul_pos_right (rate_sign h.pos hf') hx.le
  change -Node.Elliptic.rate a b (jac (F a b f v) z)<0 at hrate
  rw [F,Node.jac_left,Node.Elliptic.flow,trace_jac] at hrate
  have hpos : 0<Node.Elliptic.rate a b (jac f z) := by
    linarith only [hrate,mul_nonneg_of_nonpos_of_nonpos hv.2 (mul_neg_of_pos_of_neg (D_pos h.pos) hp).le]
  rw [h.tr_now] at hr
  linarith only [hr,hp,mul_nonpos_of_nonpos_of_nonneg ht hpos.le]
end Venture
end Chambers.Fence.Crowd
