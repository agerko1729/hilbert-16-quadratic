import StrandRules261

/-! Coefficient and height bounds uniform in
    C. The forcing is measured in units C+1. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Fade
open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
open ChamberWeakWall (Wall)
variable {p:Params} {z:Space}
namespace Edge
variable {d u r l N B T Y q C A:ℝ}
def D (p:Params):=p.A*p.t/2
structure Stock (p:Params) (B d u r N T Y:ℝ):Prop where
  rules:Rules d u r N T Y
  index:p.q∈Icc d u
  big:1<p.A
  top:p.A<N
  pos:0<p.C
  low:1≤p.C*N
  factor:0<B
  equal:B^2=p.C+1
  size:p.e= -8*B^2*T
  trace:p.j=(1+p.q)*p.t^2-p.C*p.A^2-p.e*p.A

namespace Stock
variable (h:Stock p B d u r N T Y) {y:ℝ}
include h
theorem qp:0<p.q:=h.rules.pos.trans_le h.index.1
theorem qu:p.q<1/3:=(h.index.2.trans_lt h.rules.above).trans h.rules.short
theorem tp:0<p.t:=by have hh:=h.qp;unfold Params.t;positivity
theorem tu:p.t≤1:=(inv_le_one_of_one_le₀ (by linarith only [h.qp]))
theorem np:0<N:=by linarith only [h.rules.big]
theorem ap:0<p.A:=zero_lt_one.trans h.big
theorem Bbig:1<B:=by nlinarith only [h.equal,h.pos,h.factor]
theorem Bh:1<B^2:=by linarith only [h.equal,h.pos]
theorem Tp:0<T:=zero_lt_one.trans h.rules.long
theorem Dpos:0<D p:=half_pos (mul_pos h.ap h.tp)
theorem high:2*D p≤p.A:=by
  unfold D;linarith only [mul_le_of_le_one_right h.ap.le h.tu]
theorem js:(1+p.q)*p.t^2≤2:=
  (mul_le_mul (by linarith only [h.qu]:1+p.q≤2)
    (show p.t^2≤1 by nlinarith only [h.tp,h.tu]) (sq_nonneg _) (by norm_num)).trans_eq (mul_one _)
theorem stock:p.A*p.t+N^2/d<p.j ∧ p.j≤9*B^2*N*T:=by
  have hT:=h.rules.high
  have hp:=h.ap
  have hq:=h.qp
  have hc:=h.pos
  have ht:=h.tp
  have h₀:0≤(1+p.q)*p.t^2:=by positivity
  have h₁:0≤p.C*p.A^2:=by positivity
  have ha:p.A≤T:=by linarith only [h.top,hT,h.np]
  have hh: p.C*p.A^2 ≤ B^2*T*p.A:=by
    have he:=mul_le_mul (show p.C≤B^2 by linarith only [h.equal]) ha hp.le (sq_nonneg B)
    linarith only [mul_le_mul_of_nonneg_right he hp.le]
  have he:=le_mul_of_one_le_right (mul_nonneg (sq_nonneg B) h.Tp.le) h.big.le
  have hl:=le_mul_of_one_le_left h.Tp.le h.Bh.le
  have hi:=mul_le_mul_of_nonneg_left h.top.le (mul_nonneg (sq_nonneg B) h.Tp.le)
  rw [h.trace,h.size]
  constructor
  · linarith only [he,hl,hh,h₀,h.rules.size,h.np,h.Tp,mul_le_of_le_one_right hp.le h.tu,h.top]
  linarith only [h₁,h.js,hi,he,hl,hT,h.rules.big]

theorem dry (hy:y<0):0<p.R y:=by
  have hc:=h.pos
  have ht:=h.Tp
  have hd:=h.rules.pos
  have hn:=h.np
  let v:=p.A*p.t/y
  have he:-N^2/d<(p.A-1)*v+p.q*v^2:=by
    rw [div_lt_iff₀ hd]
    have hp:(p.A-1)^2<N^2:=by nlinarith only [h.top,h.big,hn]
    have hi:=mul_le_mul_of_nonneg_right h.index.1 (mul_nonneg hd.le (sq_nonneg v))
    linarith only [hp,hi,sq_nonneg (d*v+(p.A-1)/2),sq_nonneg N]
  have hh:p.R y=p.C*y^2-8*B^2*T*y+p.j-p.A*p.t+(p.A-1)*v+p.q*v^2:=by
    rw [p.R_expand hy.ne,h.size];unfold v;ring
  have hb:0≤-8*B^2*T*y:=mul_nonneg_of_nonpos_of_nonpos (by nlinarith only [mul_nonneg (sq_nonneg B) ht.le]) hy.le
  rw [neg_div] at he
  rw [hh]
  linarith only [h.stock.1,he,hb,mul_nonneg hc.le (sq_nonneg y)]

theorem cap (hy:0<y) (he:p.R y=0):y≤16*N*T:=by
  have hp:=h.big
  have ht:=h.tp
  have hq:=h.qp
  have hd:=h.rules.pos
  have ha:0≤(p.A-1)*p.A*p.t/y+p.q*p.A^2*p.t^2/y^2:=by positivity
  rw [p.R_expand hy.ne',h.size] at he
  have hh:p.C*y≤8*B^2*T:=by
    apply (mul_le_mul_iff_left₀ hy).mp
    linarith only [h.stock.1,he,ha,show 0≤N^2/d by positivity]
  apply (mul_le_mul_iff_right₀ h.pos).mp
  have h₁:p.C≤p.C*N:=le_mul_of_one_le_right h.pos.le (by linarith only [h.rules.big])
  have h₂:B^2≤2*p.C*N:=by linarith only [h.low,h₁,h.equal]
  linarith only [hh,mul_le_mul_of_nonneg_right h₂ h.Tp.le]

theorem taller (hy:0<y) (hs:0<Confinement.slope p y):T<y:=by
  by_contra! he
  have hp:=h.big
  have ht:=h.tp
  have hq:=h.qp
  have hb:0≤Confinement.c₁ p/y^2+2*Confinement.c₂ p/y^3:=by
    unfold Confinement.c₁ Confinement.c₂;positivity
  unfold Confinement.slope at hs
  rw [h.size,h.equal] at hs
  linarith only [hs,hb,mul_le_mul_of_nonneg_left he h.pos.le,h.Tp,mul_pos h.pos h.Tp]
end Stock
end Edge
end Chambers.Sct.Jump.Fade
