import SkiesJetSecant261

/-! The three angular directions lie strictly between the
two eigenlines of the finite saddle. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Jet.Table
open Chambers.Affine Sct Sct.Cut
variable (P:Table) {x:ℝ}
def α:=1-P.k*P.Zeta
def Opened:=P.z/P.c<1-P.k*P.z
theorem sp : 0<P.sec.a:=by
  change 0<1-P.Zeta+P.d*P.y+2*P.y^2
  rw [show 1-P.Zeta+P.d*P.y+2*P.y^2=(1-P.z)*(1+P.y^2)+P.d*P.y+P.y^2 by unfold Zeta;ring,P.ze']
  have:=P.big;have:=P.dp;have:=P.yp;positivity
theorem sp' : P.sec.d=P.d:=rfl
theorem mixed (h:P.Aligned):P.z/P.c-P.z/P.a=P.d*P.y+(2+P.p*P.z)*P.y^2:=by
  have he:P.r*(P.h-P.B)=P.k*(P.a-P.c)-(P.k+1)*P.b-2:=by
    rw [mul_sub,P.he h,P.re];unfold a b c;ring
  have hd:P.d*P.B=P.y*(P.k*(P.a-P.c)-(P.k+1)*P.b-2):=by rw [P.de,mul_assoc,he]
  unfold z
  field_simp [P.apos.ne',P.cpos.ne',P.big.ne']
  have hy:=P.ye'
  unfold k b at *
  linear_combination -P.y*P.a*P.c*hd-(P.a-P.c)*hy
theorem product : P.z/P.c*(P.z/P.a)=P.k*P.z*(1-P.z)*P.y^2:=by
  rw [P.ze'];unfold z;field_simp [P.apos.ne',P.cpos.ne',P.big.ne']
  linear_combination -P.b*P.ye'
theorem alpha_pos (ho:P.Opened) : 0<P.α:=by
  have he:P.k*P.y^2<1/P.c:=by
    apply (lt_div_iff₀ P.cpos).mpr
    apply lt_of_mul_lt_mul_right _ P.apos.le;linarith only [P.ye',P.xab]
  unfold Opened at ho
  unfold α Zeta
  have hm:=mul_lt_mul_of_pos_left he P.zp
  rw [mul_one_div] at hm;linarith only [ho,hm]
theorem width (h:P.Aligned) (ho:P.Opened) :
    0<P.α^2-P.d*P.y*P.α-P.sec.a*P.y^2:=by
  have he:0<1-P.k*P.z:=lt_trans (div_pos P.zp P.cpos) ho
  have hq:=mul_pos (sub_pos.mpr ho) (add_pos he (div_pos P.zp P.apos))
  have hj: P.α^2-P.d*P.y*P.α-P.sec.a*P.y^2=
      (1+P.y^2)*((1-P.k*P.z-P.z/P.c)*(1-P.k*P.z+P.z/P.a)):=by
    have hm:=P.mixed h
    have hl:=P.product
    change _-_- (1-P.Zeta+P.d*P.y+2*P.y^2)*P.y^2=_
    unfold α Zeta k at *
    linear_combination (1+P.y^2)*(1-(P.p+1)*P.z)*hm+(1+P.y^2)*hl
  rw [hj];exact mul_pos (by positivity) hq
theorem base_side : Cut.lo P.sec< -P.y ∧ -P.y<Cut.hi P.sec:=by
  obtain ⟨_,_,_,ht,hs,hp⟩:=colors P.sp
  rw [P.sp'] at hs
  change _= -(1-P.z*(1+P.y^2)+P.d*P.y+2*P.y^2) at hp
  have he:(P.y+Cut.lo P.sec)*(P.y+Cut.hi P.sec)= -(1-P.z)*(1+P.y^2):=by
    linear_combination P.y*hs+hp
  rw [P.ze'] at he
  have hn: (P.y+Cut.lo P.sec)*(P.y+Cut.hi P.sec)<0:=by
    rw [he];exact mul_neg_of_neg_of_pos (neg_neg_of_pos (one_div_pos.mpr P.big)) (by positivity)
  have hv:=neg_of_mul_neg_left hn (add_pos P.yp ht).le
  constructor <;> linarith only [hv,P.yp,ht]
theorem room (h:P.Aligned) (ho:P.Opened):P.y*Cut.hi P.sec<P.α:=by
  obtain ⟨_,_,ht,_,hs,hp⟩:=colors P.sp
  rw [P.sp'] at hs
  have he:(P.α-P.y*Cut.hi P.sec)*(P.α-P.y*Cut.lo P.sec)=
      P.α^2-P.d*P.y*P.α-P.sec.a*P.y^2:=by linear_combination -P.y*P.α*hs+P.y^2*hp
  have hn:0<P.α-P.y*Cut.lo P.sec:=sub_pos.mpr
    ((mul_neg_of_pos_of_neg P.yp ht).trans (P.alpha_pos ho))
  exact sub_pos.mp (pos_of_mul_pos_left (he.symm ▸ P.width h ho) hn.le)
theorem cubic (x:ℝ) : P.sec.cubic x=(x+P.y)*((x-Cut.lo P.sec)*(x-Cut.hi P.sec)+P.α-P.y*x):=by
  obtain ⟨_,_,_,_,hs,hp⟩:=colors P.sp
  rw [show (x-Cut.lo P.sec)*(x-Cut.hi P.sec)=x^2-P.sec.d*x-P.sec.a by linear_combination -x*hs+hp]
  unfold Base.cubic sec pres Base.d Base.a Base.b Base.h α;ring
theorem poles (h:P.Aligned) (ho:P.Opened) :
    (∀x≤Cut.lo P.sec,P.sec.cubic x<0) ∧ (∀x,Cut.hi P.sec≤x → 0<P.sec.cubic x):=by
  obtain ⟨hl,hr⟩:=P.base_side
  have hs:=P.room h ho
  have he:0<Cut.hi P.sec:= (colors P.sp).2.2.2.1
  constructor
  · intro x hx;rw [P.cubic];apply mul_neg_of_neg_of_pos
    · linarith only [hx,hl]
    have hd:=mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx) (sub_nonpos.mpr (hx.trans (hl.trans hr).le))
    linarith only [hd,hs,mul_le_mul_of_nonneg_left (hx.trans (hl.trans hr).le) P.yp.le]
  intro x hx;rw [P.cubic];apply mul_pos
  · linarith only [hx,hr]
  have hd:0<x-Cut.lo P.sec-P.y:=by linarith only [he,hx,hl]
  linarith only [mul_nonneg hd.le (sub_nonneg.mpr hx),hs]
end Chambers.Skies.Median.Jet.Table