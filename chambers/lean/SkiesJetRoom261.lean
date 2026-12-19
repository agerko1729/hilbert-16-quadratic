import SkiesJetRates261
open Set Filter Function
noncomputable section
namespace Chambers.Skies.Median.Jet.Table
variable (P:Table)
def e:=P.p*P.B/P.k
def g1:=(2*P.p+1)*P.B/P.r
def g2:=P.k*P.B/(P.p+2)
def D0:=P.B/(2*P.p*(2*P.p+1))
def term:=P.v*(P.e-1)+P.e*(P.g1-1)
def tail:=P.v*(P.g1-1)+P.g1*(P.g2-1)
def Qend:=P.A*P.term-P.e*P.tail
def U0:=1-P.p*P.b
theorem open_gap (ho:P.Opened):P.b<P.U0*P.c:=by
  have h:=(div_lt_iff₀ P.cpos).mp ho
  have hi:=mul_lt_mul_of_pos_right h P.big
  unfold z k U0 b at *
  have:=P.big
  field_simp at h;linarith only [h]
theorem small (ho:P.Opened):0<P.U0:=pos_of_mul_pos_left (P.bpos.trans (P.open_gap ho)) P.cpos.le
theorem boundB (ho:P.Opened):P.B<1+1/P.p:=by
  have he:=P.small ho
  unfold U0 b at he
  have hi:P.B-1<1/P.p:=(lt_div_iff₀ P.power).mpr (by linarith only [he])
  linarith only [hi]
theorem series : 0<P.e ∧ P.e<P.g1 ∧ P.g1<P.g2 ∧ P.g2<P.B:=by
  have he:P.p+2>0:=by linarith only [P.power]
  refine ⟨div_pos (mul_pos P.power P.big) P.kpos,?_,?_,?_⟩
  · apply (div_lt_div_iff₀ P.kpos P.rpos).mpr
    unfold k r;linarith only [P.big]
  · apply (div_lt_div_iff₀ P.rpos he).mpr
    unfold k r;linarith only [P.big]
  apply (div_lt_iff₀ he).mpr;unfold k;linarith only [P.big]
theorem one_sub_e:1-P.e=P.U0/P.k:=by unfold e U0 b;field_simp [P.kpos.ne'];unfold k;ring
theorem inside (ho:P.Opened):P.e<1:=sub_pos.mp (P.one_sub_e.symm ▸ div_pos (P.small ho) P.kpos)
theorem moment : Patch.high P.p P.point=P.B^(2*P.p)*P.D0*P.Qend:=by
  have:=P.power
  have he:Patch.W4 P.p P.V P.S P.T 1 P.B=P.D0*P.Qend:=by
    unfold Patch.W4 V S T a b c D0 Qend term tail e g1 g2 r k
    field_simp;ring
  change P.B^(2*P.p)*Patch.W4 P.p P.V P.S P.T 1 P.B=_
  rw [he,mul_assoc]
theorem Dpos:0<P.D0:=by have:=P.power;unfold D0;exact div_pos P.big (by positivity)
theorem term_neg (ho:P.Opened) : P.term<0:=by
  have hs:=P.series
  have he:=P.inside ho
  rcases le_or_gt P.g1 1 with h₁|h₁
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg P.side (sub_neg.mpr he))
      (mul_nonpos_of_nonneg_of_nonpos hs.1.le (sub_nonpos.mpr h₁))
  have ht:P.g1<P.B-1/P.k:=by
    have hh:1*P.r<(2*P.p+1)*P.B:=(lt_div_iff₀ P.rpos).mp h₁
    apply (div_lt_iff₀ P.rpos).mpr
    apply lt_of_mul_lt_mul_right _ P.kpos.le
    have hi:1/P.k*P.r*P.k=P.r:=by field_simp [P.kpos.ne']
    rw [sub_mul,sub_mul,hi]
    unfold k r at *;linarith only [hh,P.big]
  have hv:P.B-1/P.k-1<P.v*(1-P.e):=by
    rw [P.one_sub_e]
    apply lt_of_mul_lt_mul_right _ P.kpos.le
    rw [sub_mul,sub_mul,one_div_mul_cancel P.kpos.ne',mul_assoc,div_mul_cancel₀ _ P.kpos.ne']
    have hj:=P.open_gap ho
    unfold U0 k b c at *;linarith only [hj]
  unfold term
  linarith only [mul_lt_mul_of_pos_right he (sub_pos.mpr h₁),ht,hv]
theorem larger : P.term<P.e*P.tail:=by
  have he:=P.series
  have h₁:0<P.e*P.g1-2*P.e+1:=by
    nlinarith only [mul_pos he.1 (sub_pos.mpr he.2.1),sq_nonneg (P.e-1)]
  have h₂:0<P.g1*P.g2-2*P.g1+1:=by
    nlinarith only [mul_pos (he.1.trans he.2.1) (sub_pos.mpr he.2.2.1),sq_nonneg (P.g1-1)]
  unfold term tail;linarith only [mul_pos P.side h₁,mul_pos he.1 h₂]
theorem Qneg (ho:P.Opened):P.Qend<0:=by
  unfold Qend;linarith only [mul_lt_mul_of_neg_right (P.gt.trans P.lt) (P.term_neg ho),P.larger]
end Chambers.Skies.Median.Jet.Table

namespace Chambers.Skies.Median.Jet.Patch
theorem Terrain.room_pos {p:ℝ} {x:Patch} (h:Terrain p x):0<room p x:=by
  let P:=h.toBase.table
  apply mul_pos_of_neg_of_neg (neg_neg_of_pos (sq_pos_of_pos h.toBase.lam_pos))
  change high P.p P.point<0
  rw [P.moment]
  exact mul_neg_of_pos_of_neg (mul_pos (Real.rpow_pos_of_pos P.big _) P.Dpos) (P.Qneg h.opens)
end Chambers.Skies.Median.Jet.Patch