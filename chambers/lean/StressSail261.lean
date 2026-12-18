import StressBronze261
/-! Inward directions are chosen from positive
quadratics adapted to the angular and saddle walls. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd.Stress
open SecPair.Base
open Bench (bias)
variable (P : Par)
def sum := P.a*J P+P.d^2*gap P
def price := D P/sum P
def sail := prescribe P (-P.x*P.a*price P) ((P.u*P.a+gap P)*price P)
def spread := P.a*(1+3*P.u)+3*gap P
def speed := price P*spread P
variable {P}
namespace Box
variable (h : Box P) (hd : P.d<0)
include h hd
theorem sum_pos : 0<sum P := by
  rcases h.angle.eq_or_lt with hh|hh
  · exact add_pos_of_pos_of_nonneg (mul_pos (h.peg_wall (h.other_neg (.inl hd)) hh.symm) (h.J_pos hd))
      (mul_nonneg (sq_nonneg _) h.angle)
  exact add_pos_of_nonneg_of_pos (mul_nonneg h.up (h.J_pos hd).le) (mul_pos (sq_pos_of_ne_zero hd.ne) hh)
theorem price_eq : price P*sum P=D P := div_mul_cancel₀ _ (h.sum_pos hd).ne'
theorem price_pos (ha : 0<P.a) : 0<price P := div_pos (h.D_pos ha) (h.sum_pos hd)
theorem spread_pos : 0<spread P := by
  have ht:=h.low
  have hu:=h.up
  unfold spread
  rcases h.angle.eq_or_lt with hh|hh
  · have hp:=h.peg_wall (h.other_neg (.inl hd)) hh.symm
    rw [←hh];positivity
  positivity
theorem inbound : lead P (sail P)=P.a*price P ∧ mix P (sail P)= -P.x*P.a*price P ∧
    tail P (sail P)=(P.u*P.a+gap P)*price P := by
  apply prescribed _ _ _ _ h.hot.ne'
  have hh:=h.price_eq hd
  unfold sum J at hh
  linear_combination hh
theorem inner (ha : 0<P.a) (hg : 0<gap P) : pos P (sail P) := by
  obtain ⟨h₁,h₂,h₃⟩:=h.inbound hd
  intro z hz
  rw [h₁,h₂,h₃]
  have he : 0<z.1^2-P.x*z.1*z.2+P.u*z.2^2:=by
    by_cases he : z.2=0
    · simpa [he] using sq_pos_of_ne_zero (fun hv=>hz (Prod.ext hv he))
    unfold gap at hg
    linarith only [mul_pos hg (sq_pos_of_ne_zero he),sq_nonneg (2*z.1-P.x*z.2)]
  have hh:=mul_pos (h.price_pos hd ha) (add_pos_of_pos_of_nonneg (mul_pos ha he)
      (mul_nonneg hg.le (sq_nonneg z.2)))
  linarith only [hh]
theorem accel : f' P (sail P)=speed P := by
  unfold f' speed spread
  rw [(h.inbound hd).1,(h.inbound hd).2.2];ring
theorem velocity (ha : 0<P.a) : 0<speed P:=mul_pos (h.price_pos hd ha) (h.spread_pos hd)
theorem torque : (sail P).H=P.a*((price P-1)/P.d) := by
  have he:=(h.inbound hd).1
  unfold lead at he
  rw [show (sail P).C=1 from rfl] at he
  field_simp [hd.ne];linear_combination he
theorem change_r : L P*root P*r' P (sail P)=(1+P.r^2)*root P-3*price P*(P.a*root P+gap P) := by
  rw [movement _ _ (h.root_pos (h.other_neg (.inl hd))).ne',show (sail P).C=1 from rfl]
  unfold sample
  obtain ⟨h₁,h₂,h₃⟩:=h.inbound hd
  rw [h₁,h₂,h₃];unfold root;ring
theorem change_gap : N P*g' P (sail P)=gap P*(3*price P*(P.a+4)+drift P (sail P)) := by
  rw [transfer _ _ (h.root_pos (h.other_neg (.inl hd))).ne']
  unfold sample
  obtain ⟨h₁,h₂,h₃⟩:=h.inbound hd
  rw [h₁,h₂,h₃];unfold mid gap;ring
theorem price_cont : ContinuousAt price P := by
  have hn:=(h.sum_pos hd).ne'
  have hc:=cont_D
  have hj:=cont_a
  have hk:=cont_gap
  have hb:=cont_bias
  unfold price sum J d x r u at *;fun_prop (disch:=assumption)
theorem speed_at : ContinuousAt speed P := by
  have hp:=h.price_cont hd
  have hj:=cont_a
  have hk:=cont_gap
  unfold speed spread u;fun_prop
theorem sail_cont : ContinuousAt sail P := by
  have hp:=h.price_cont hd
  have hj:=cont_a
  have hk:=cont_gap
  have hb:=cont_bias
  have ht:=h.hot.ne'
  unfold sail prescribe d x u r v;fun_prop (disch:=assumption)
end Box
end Chambers.Fence.Crowd.Stress
