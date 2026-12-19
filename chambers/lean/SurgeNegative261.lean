import SurgeDiff261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
namespace Sweep
open Chambers.Affine
variable {t:ℝ}
variable {u:Arc}
variable (h:Area q C r)
include h
theorem factors:0<C ∧ e q C r<0 ∧ 0<j q C r ∧ 0<e q C r+2*j q C r:=by
  have hc:0<C:=Rock.cpos h.small
  have ht:=h.lift
  have ha:=h.mode
  have hk:=h.k
  have he:e q C r<0:=by
    unfold e;exact sub_neg.mpr ((sub_neg.mpr h.bottom).trans (by positivity))
  have hj:0<e q C r+2*j q C r:=by
    unfold e j
    nlinarith only [mul_pos (sub_pos.mpr h.zone) hc,mul_pos (sub_pos.mpr h.zone) ha,h.bottom,
      mul_pos (show 0<1+K r+2*(K r)^2 by positivity) ht]
  exact ⟨hc,he,by linarith only [hj,he],hj⟩
theorem slopes:k' q C r<dx' q C r ∧ dx' q C r<0 ∧ s' q C r<0:=by
  obtain ⟨_,he,hj,_⟩:=factors h
  have hx:dx' q C r<0:=mul_neg_of_pos_of_neg (by linarith only [h.hi]) he
  have hg:0<dh' q C r:=mul_pos h.T (add_pos hj (mul_pos h.k h.fast))
  have hs:s' q C r<0:=div_neg_of_neg_of_pos (sub_neg.mpr (hx.trans hg)) (sub_pos.mpr h.zone)
  exact ⟨add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (by linarith only [h.k]) hs),hx,hs⟩
theorem cheaper:bill q C r<0:=by
  obtain ⟨hc,he,hj,hp⟩:=factors h
  obtain ⟨hk,hd,hs⟩:=slopes h
  have ha:0<1+K r:=by linarith only [h.k]
  have hb:dy' q C r<0:=mul_neg_of_neg_of_pos (by linarith only [hc]) ha
  have hv:dz' q C r< -2*(1+K r)*e q C r:=by
    have hw:0<1-4*q*C:=by linarith only [mul_neg_of_neg_of_pos h.hi hc]
    unfold dz'
    linarith only [mul_pos (mul_pos hw h.k) h.fast,hj]
  let N:=(1+K r)/(-q)
  have hh:0<N:=div_pos ha (neg_pos.mpr h.hi)
  have hx:N*dx' q C r=3*(1+K r)*e q C r:=by
    have hn:=h.hi.ne
    unfold N dx';field_simp
  have hy:N<3*a r+(5*K r-1)*fund q-2*K r*lift q:=by
    have hg:0<(3*K r-1)*lift q:=mul_pos (by linarith only [h.zone]) h.lift
    have hw:0<(4*K r-2)*(1/(-q)):=mul_pos (by linarith only [h.zone]) (one_div_pos.mpr (neg_pos.mpr h.hi))
    unfold N fund
    simp only [div_eq_mul_inv] at hw ⊢
    nlinarith only [hg,hw,h.mode]
  unfold bill
  linarith only [mul_lt_mul_of_neg_right hy (hk.trans hd),mul_lt_mul_of_pos_left hk hh,hx,hb,hv,
    mul_neg_of_pos_of_neg hp hs,mul_neg_of_pos_of_neg ha he]
end Sweep
end Chambers.Rock.Surge