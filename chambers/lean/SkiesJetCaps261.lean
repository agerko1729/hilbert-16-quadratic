import SkiesJetSides261
open Set Filter Function
noncomputable section
namespace Chambers.Skies.Median.Jet.Table
variable {P:Table} {M:ℝ}
def lam' (P:Table):=P.H/P.V
def C₀ (p M:ℝ):=M^(2*p)*(M/(2*p*(2*p+1)))
theorem ico (P:Table):1<P.c:=by unfold c;linarith only [P.side]
theorem lampos (P:Table):0<P.lam':=div_pos P.Hpos P.Vpos
theorem lambound (ha:P.h<P.A):P.lam'≤1/(P.b*P.c):=by
  apply (div_le_div_iff₀ P.Vpos (mul_pos P.bpos P.cpos)).mpr
  have hi:P.H≤P.a:=sub_le_sub_right ha.le 1
  unfold V;linarith only [mul_le_mul_of_nonneg_right hi (mul_pos P.bpos P.cpos).le]
namespace Sides
variable (s:Sides P M)
include s
theorem hp:0<M:=(by linarith only [s.three])
theorem bb:P.b≤M:=by unfold b;linarith only [s.bound]
theorem vv:P.v≤M*P.h:=by have:=s.above;unfold c at this;linarith only [this]
theorem aa:P.a≤M*P.h:=by unfold a;linarith only [s.outside]
theorem many:P.V≤M^3*P.h^2:=by
  have he:=mul_le_mul (mul_le_mul s.aa s.bb P.bpos.le (mul_pos s.hp P.hp).le)
    s.above P.cpos.le (mul_pos (mul_pos s.hp P.hp) s.hp).le
  unfold V;linarith only [he]
theorem weight:P.B^(2*P.p)*P.D0≤C₀ P.p M:=by
  have:=P.power
  exact mul_le_mul (Real.rpow_le_rpow P.big.le s.bound (by positivity))
    (div_le_div_of_nonneg_right s.bound (by positivity)) P.Dpos.le (Real.rpow_nonneg s.hp.le _)
theorem hsmall (hl:P.L≤0) (ht:2≤P.h):
    1≤M*P.b ∧ P.h*P.U0≤M*(2+M):=by
  have hb:=P.Lhi hl
  have he:1≤P.H:=by unfold H;linarith only [ht]
  have hu:1/P.H+1/P.c≤2:=by
    linarith only [one_div_le_one_div_of_le zero_lt_one he,one_div_le_one_div_of_le zero_lt_one P.ico.le]
  constructor
  · unfold U0 at hb
    linarith only [hb,mul_le_mul_of_nonneg_left hu P.bpos.le,mul_le_mul_of_nonneg_right s.power P.bpos.le]
  have hh:P.h/P.H≤2:=(div_le_iff₀ P.Hpos).mpr (by unfold H;linarith only [ht])
  have hv:P.h/P.c≤M:=(div_le_iff₀ P.cpos).mpr (by unfold c;linarith only [s.hp,s.below])
  calc
    _≤P.h*(P.b*(1/P.H+1/P.c)):=mul_le_mul_of_nonneg_left hb P.hp.le
    _=P.b*(P.h/P.H+P.h/P.c):=by ring
    _≤_:=mul_le_mul s.bb (add_le_add hh hv)
      (add_nonneg (div_nonneg P.hp.le P.Hpos.le) (div_nonneg P.hp.le P.cpos.le)) s.hp.le
theorem lamsmall (ha:P.h<P.A) (hl:1≤M*P.b):P.h*P.lam'≤M^2:=by
  calc
    _≤P.h*(1/(P.b*P.c)):=mul_le_mul_of_nonneg_left (lambound ha) P.hp.le
    _≤M^2:=by
      rw [mul_one_div];apply (div_le_iff₀ (mul_pos P.bpos P.cpos)).mpr
      have hs:P.h≤M*P.c:=by unfold c;linarith only [s.below,s.hp]
      linarith only [hs,mul_le_mul_of_nonneg_right hl (mul_pos s.hp P.cpos).le]
theorem size_cap (ho:P.Opened) (hl:P.L≤0) (ht:2≤P.h):P.h*(P.V/P.H^4*P.L^2)≤16*M^3:=by
  have hd:P.L^2≤1:=by nlinarith only [Llo ho,hl]
  have he:P.h^4≤16*P.H^4:=by
    have hh:P.h≤2*P.H:=by unfold H;linarith only [ht]
    linarith only [pow_le_pow_left₀ P.hp.le hh 4]
  have hj:P.h*P.V*P.L^2≤16*M^3*P.H^4:=by
    have hg:=mul_le_mul s.many hd (sq_nonneg _) (mul_nonneg (pow_nonneg s.hp.le _) (sq_nonneg _))
    have hu:=mul_le_mul_of_nonneg_left hg P.hp.le
    have hv:=mul_le_mul_of_nonneg_left P.hbig.le (mul_pos (pow_pos s.hp 3) (pow_pos P.hp 3)).le
    linarith only [hu,hv,mul_le_mul_of_nonneg_left he (pow_nonneg s.hp.le 3)]
  rw [show P.h*(P.V/P.H^4*P.L^2)=(P.h*P.V*P.L^2)/P.H^4 by ring]
  exact (div_le_iff₀ (pow_pos P.Hpos 4)).mpr hj
end Sides
end Chambers.Skies.Median.Jet.Table