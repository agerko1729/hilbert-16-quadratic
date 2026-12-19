import SkiesJetRoom261
open Set Filter Function
noncomputable section
namespace Chambers.Skies.Median.Jet.Table
variable {P:Table} {d D M:ℝ}
def bound (p d D:ℝ):=5+D+(1+1/p)*(1+(5+D)/d)+(p+2)
structure Sides (P:Table) (M:ℝ):Prop where
  three:3<M
  power:P.p+2≤M
  bound:P.B≤M
  outside:P.A≤M*P.h
  below:P.h≤M*P.v
  above:P.c≤M*P.h
theorem hbig (P:Table):1<P.h:=P.gt.trans_le P.time
theorem hp (P:Table):0<P.h:=P.big.trans_le P.time
theorem Ap (P:Table):0<P.A:=P.big.trans P.lt
theorem kbig (P:Table):1<P.k:=by unfold k;linarith only [P.power]
theorem clearance (h:P.Aligned):P.B+1<P.A:=by
  apply lt_of_mul_lt_mul_left _ P.kpos.le
  have hi:=P.he h
  rw [P.re] at hi
  linarith only [hi,mul_le_mul_of_nonneg_left P.time P.kpos.le,P.hp,mul_pos P.kpos P.side]
theorem shell (h:P.Wobbles) (ho:P.Opened) (hm:0<d)
    (hu:d*P.h^2≤P.A*P.B*P.v) (hv:P.A*P.B*P.v≤D*P.h^2):Sides P (bound P.p d D):=by
  have hd:0<D:=pos_of_mul_pos_left ((mul_pos (mul_pos P.Ap P.big) P.side).trans_le hv) (sq_nonneg _)
  have hs:0<5+D:=by linarith only [hd]
  have hv':P.v≤D*P.h:=by
    apply le_of_mul_le_mul_left _ P.hp
    have hz:P.h≤P.A*P.B:=by linarith only [h.2,mul_lt_mul_of_pos_left P.gt P.Ap]
    linarith only [hv,mul_le_mul_of_nonneg_right hz P.side.le]
  have ha:P.A≤(5+D)*P.h:=by
    apply le_of_mul_le_mul_left _ P.kpos
    have hi:=P.he h.1
    rw [P.re] at hi
    linarith only [hi,mul_le_mul_of_nonneg_left hv' P.kpos.le,mul_lt_mul_of_pos_right P.kbig P.hp,
      mul_lt_mul_of_pos_left P.gt P.kpos,P.hbig]
  have hb:= (P.boundB ho).le
  let B:=1+1/P.p
  let M:=bound P.p d D
  have hj:0<B:=P.big.trans_le hb
  have hg:0<B*((5+D)/d):=mul_pos hj (div_pos hs hm)
  have he:M=5+D+B+B*((5+D)/d)+(P.p+2):=by unfold M bound B;ring
  have ha':5+D≤M:=by linarith only [he,hj,hg,P.power]
  have hb':B≤M:=by linarith only [he,hs,hg,P.power]
  have hc':B*((5+D)/d)≤M:=by linarith only [he,hs,hj,P.power]
  have hc:P.h≤B*((5+D)/d)*P.v:=by
    have ht:=mul_le_mul_of_nonneg_right
      (mul_le_mul ha (show P.B≤B from hb) P.big.le (mul_pos hs P.hp).le) P.side.le
    apply le_of_mul_le_mul_right _ (mul_pos hm P.hp)
    have hw:B*((5+D)/d)*P.v*(d*P.h)=(5+D)*P.h*B*P.v:=by field_simp
    rw [hw];linarith only [hu,ht]
  exact ⟨by change 3<M;linarith only [ha',hd],by change _≤M;linarith only [he,hs,hj,hg],
    hb.trans hb',ha.trans (mul_le_mul_of_nonneg_right ha' P.hp.le),hc.trans (mul_le_mul_of_nonneg_right hc' P.side.le),
    (show P.c≤(5+D)*P.h by unfold c;linarith only [P.hbig,hv']).trans (mul_le_mul_of_nonneg_right ha' P.hp.le)⟩
theorem Lsimple (P:Table):P.L=P.H*(1/P.a+P.U0/P.b-1/P.c)-1:=by
  unfold L U0 S V;field_simp [P.apos.ne',P.bpos.ne',P.cpos.ne'];ring
theorem Llo (ho:P.Opened): -1<P.L:=by
  have he:1/P.c<P.U0/P.b:=(div_lt_div_iff₀ P.cpos P.bpos).mpr (by simpa using P.open_gap ho)
  have hi:0<1/P.a+P.U0/P.b-1/P.c:=by linarith only [he,one_div_pos.mpr P.apos]
  rw [P.Lsimple];linarith only [mul_pos P.Hpos hi]
theorem Lhi (hl:P.L≤0):P.U0≤P.b*(1/P.H+1/P.c):=by
  rw [P.Lsimple] at hl
  have he:1/P.a+P.U0/P.b-1/P.c≤1/P.H:=(le_div_iff₀ P.Hpos).mpr (by linarith only [hl])
  rw [mul_comm P.b,←div_le_iff₀ P.bpos]
  linarith only [he,one_div_pos.mpr P.apos]
end Chambers.Skies.Median.Jet.Table