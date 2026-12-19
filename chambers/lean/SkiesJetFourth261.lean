import SkiesJetError261

/-! At h=B the usual polynomial division formula for the
deformation parameter has a removable singularity. We use
the value of the fourth-degree polynomial at B instead. -/
open Set
noncomputable section
namespace Chambers.Skies.Median.Jet.Table
variable (P:Table)
def a:=P.A-1
def b:=P.B-1
def c:=P.v+1
def H:=P.h-1
def V:=P.a*P.b*P.c
def S:=P.a*P.b-(P.a+P.b)*P.c
def T:=P.c-P.a-P.b
theorem bpos : 0<P.b:=sub_pos.mpr P.gt
theorem apos : 0<P.a:=sub_pos.mpr (P.gt.trans P.lt)
theorem cpos : 0<P.c:=add_pos P.side zero_lt_one
theorem Hpos : 0<P.H:=sub_pos.mpr (P.gt.trans_le P.time)
theorem Vpos : 0<P.V:=mul_pos (mul_pos P.apos P.bpos) P.cpos
theorem G_eq (x:ℝ) : P.G (1+x)=P.V+P.S*x+P.T*x^2+x^3:=by
  unfold G V S T a b c;ring

def f:=P.p*(P.p+1)/2
def s:=P.p*(2*P.p+1)
def n:=P.M*P.s+P.f*P.V/P.H
def weight:=P.b^2*(P.b^2+P.b*(P.T+P.H)-P.V/P.H)
def eta:=(P.M*(P.B^(-2*P.p)-1+2*P.p*P.b)+P.p*P.b^3-P.n*P.b^2)/P.weight
def tau:=(2+P.p)*P.eta
def t:=P.n-P.eta*P.V/P.H
def u:=P.eta*(P.T+P.H)-P.p
def poly4 (x:ℝ):=P.M-2*P.p*P.M*(x-1)+P.t*(x-1)^2+P.u*(x-1)^3+P.eta*(x-1)^4
def slope4 (x:ℝ):= -2*P.p*P.M+2*P.t*(x-1)+3*P.u*(x-1)^2+4*P.eta*(x-1)^3
def roof (x:ℝ):=1-P.p*(x-1)+P.eta*(x-1)^2
theorem weight_eq : P.weight=P.b^3*(P.H-P.a)*(P.H+P.c)/P.H:=by
  unfold weight V T;field_simp [P.Hpos.ne'];ring
theorem weight_neg (ht:P.h<P.A) : P.weight<0:=by
  rw [P.weight_eq];exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pow_pos P.bpos 3)
      (sub_neg.mpr (sub_lt_sub_right ht 1))) (add_pos P.Hpos P.cpos)) P.Hpos
theorem matched (ht:P.h<P.A) : P.poly4 P.B=P.M*P.B^(-2*P.p) := by
  have he : P.eta*P.weight=P.M*(P.B^(-2*P.p)-1+2*P.p*P.b)+P.p*P.b^3-P.n*P.b^2 :=
    div_mul_cancel₀ _ (P.weight_neg ht).ne
  unfold poly4 t u weight b at *
  linear_combination he
theorem differentiates : D P.poly4 P.slope4:=by
  intro x _
  have h:=(hasDerivAt_id' x).sub_const 1
  have he:=(((hasDerivAt_const x P.M).sub (h.const_mul (2*P.p*P.M))).add
    ((h.pow 2).const_mul P.t)).add ((h.pow 3).const_mul P.u)
  unfold poly4 slope4
  convert he.add ((h.pow 4).const_mul P.eta) using 1
  ring

theorem zeroth : P.full.f 1=P.V+P.H*P.M:=by
  unfold full part blend g j Power.stack Power.funOf V a b c H
  dsimp;rw [Real.one_rpow,Real.one_rpow,Real.one_rpow];ring
theorem initial : P.full.f 1+P.full.g 1=P.S-P.p*P.V-(1+2*P.p*P.H)*P.M:=by
  unfold full part blend g j Power.stack Power.next Power.funOf V S a b c H
  dsimp;simp only [Real.one_rpow];ring
theorem second : P.full.g 1+P.full.h 1/2=P.T-P.p*P.S+P.f*P.V+(2*P.p+P.s*P.H)*P.M:=by
  unfold full part blend g j Power.stack Power.next Power.funOf V S T f s a b c H
  dsimp;simp only [Real.one_rpow];ring
def error3:=1-P.p*P.T+P.eta*P.S-P.full.h 1/2-P.t+P.H*P.u
theorem excess (x:ℝ) : P.G x*P.roof x-P.poly x-(x-P.h)*P.poly4 x=(x-1)^3*P.error3:=by
  have he: P.H*P.t=P.H*P.M*P.s+(P.f-P.eta)*P.V :=by
    unfold t n;field_simp [P.Hpos.ne'];ring
  have hi:=P.G_eq (x-1)
  rw [show 1+(x-1)=x by ring] at hi
  rw [hi]
  unfold roof poly Stack.t poly4 error3
  rw [show P.h=1+P.H by unfold H;ring]
  have hh: P.u=P.eta*(P.T+P.H)-P.p:=rfl
  linear_combination -P.zeroth -(x-1)*P.initial -(x-1)^2*P.second+(x-1)^2*he-(x-1)^4*hh
theorem cancel (ht:P.h<P.A) : P.error3=0:=by
  have he:=P.excess P.B
  rw [P.matched ht,P.at_end,show P.G P.B=0 by unfold G;ring] at he
  have hv : (P.B-1)^3*P.error3=0:=by linarith only [he]
  exact (mul_eq_zero.mp hv).resolve_left (pow_ne_zero _ P.bpos.ne')
theorem division (ht:P.h<P.A) (x:ℝ) : (x-P.h)*P.poly4 x=P.G x*P.roof x-P.poly x := by
  have he:=P.excess x;rw [P.cancel ht,mul_zero,sub_eq_zero] at he;exact he.symm
end Chambers.Skies.Median.Jet.Table