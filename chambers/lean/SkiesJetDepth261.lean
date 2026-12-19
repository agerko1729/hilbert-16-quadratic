import SkiesJetEnergy261
open Set Filter Function
noncomputable section
namespace Chambers.Skies.Median.Jet.Patch
variable {p m:ℝ} {x:Patch} {f:ℝ→Patch}
theorem primitive_shift (P:Table) (X:ℝ): W4 P.p P.deltaV P.deltaS P.deltaT 0 X=
    2*P.tau*W4 P.p P.V P.S P.T 1 X-P.poly4 X:=by
  have hp:=P.power
  let a:=P.deltaV-2*P.tau*P.V
  let b:=P.deltaS-2*P.tau*P.S
  let c:=P.deltaT-2*P.tau*P.T
  let d:= -2*P.tau
  have he:W4 P.p P.deltaV P.deltaS P.deltaT 0 X=2*P.tau*W4 P.p P.V P.S P.T 1 X+W4 P.p a b c d X:=by
    unfold W4 a b c d;ring
  have hu:a= -2*P.t+2*P.p*(2*P.p+1)*P.M:=by unfold a Table.deltaV Table.s;ring
  have hv:b= -3*P.u-2*(1+P.p)*P.t:=by unfold b Table.deltaS;ring
  have hw:c= -4*P.eta-(3+2*P.p)*P.u:=by unfold c Table.deltaT;ring
  have hj:W4 P.p a b c d X= -P.poly4 X:=by
    rw [hu,hv,hw]
    unfold W4 d Table.tau Table.poly4
    field_simp;ring
  rw [he,hj];ring

def high (p:ℝ) (x:Patch):=primitive p x x.2.1
def low (p:ℝ) (x:Patch):=primitive p x 1
def lam (p:ℝ) (x:Patch):=(h p x-1)/V x
def box (p:ℝ) (x:Patch):=U x/(h p x)^2
def depth (p:ℝ) (x:Patch):=(lam p x)^2*(high p x-low p x)
def room (p:ℝ) (x:Patch):= -(lam p x)^2*high p x
def size (p:ℝ) (x:Patch):=V x/(h p x-1)^4*(L p x)^2
def time (p:ℝ) (x:Patch):=(h p x-p/(p+2))*lam p x
namespace Moves
variable {hx:Base p x} (hf:Moves hx m f)
include hf
theorem boundary {X:ℝ→ℝ} {u:ℝ} (hu:HasDerivAt X u 0) (hb:X 0=1 ∨ X 0=x.2.1):
    HasDerivAt (fun t=>primitive p (f t) (X t))
      (m*(2*hx.table.tau*primitive p x (X 0)-hx.table.M)) 0:=by
  have he:0<X 0:=by rcases hb with he|he <;> rw [he];exacts [zero_lt_one,hx.table.big]
  apply (derive hx.power hf.V' hf.S' hf.T' hu he).congr_deriv
  have ha:potential p (f 0) (X 0)=0:=by
    unfold potential;rw [hf.val,expansion];rcases hb with hh|hh <;>rw [hh] <;>ring
  have hd: (X 0)^(2*p)*hx.table.poly4 (X 0)=hx.table.M:=by
    rcases hb with hh|hh
    · rw [hh,Real.one_rpow,Table.poly4];ring
    change X 0=hx.table.B at hh
    rw [hh,hx.table.matched hx.wobbles.2,mul_left_comm,←Real.rpow_add hx.table.big]
    rw [show 2*p+ -2*hx.table.p=0 by change 2*p+ -2*p=0;ring,Real.rpow_zero,mul_one]
  have hi:W4 p (m*hx.table.deltaV) (m*hx.table.deltaS) (m*hx.table.deltaT) 0 (X 0)=
      m*(2*hx.table.tau*W4 p (V x) (S x) (T x) 1 (X 0)-hx.table.poly4 (X 0)):=by
    have hl:=primitive_shift hx.table (X 0)
    change W4 p _ _ _ _ _= _*W4 p (V x) (S x) (T x) 1 _-_ at hl
    rw [←hl];unfold W4;ring
  rw [ha,hi,primitive]
  linear_combination -m*hd
theorem high':HasDerivAt (high p ∘ f) (m*(2*hx.table.tau*high p x-hx.table.M)) 0:=by
  have ht:=hf.boundary hf.dB (.inr (congrArg (fun z:Patch=>z.2.1) hf.val))
  rw [hf.val] at ht;exact ht
theorem low':HasDerivAt (low p ∘ f) (m*(2*hx.table.tau*low p x-hx.table.M)) 0:=
  hf.boundary (hasDerivAt_const 0 1) (.inl rfl)
theorem lam':HasDerivAt (lam p ∘ f) (-m*hx.table.tau*lam p x) 0:=by
  have he:(V ∘ f) 0≠0:=by rw [comp_apply,hf.val];exact hx.table.Vpos.ne'
  apply ((hf.h'.sub_const 1).div hf.V' he).congr_deriv
  dsimp only [comp_apply];rw [hf.val]
  change (m*hx.table.hdot*hx.table.V-hx.table.H*(m*hx.table.deltaV))/hx.table.V^2=
    -m*hx.table.tau*(hx.table.H/hx.table.V)
  rw [Table.hdot];field_simp [hx.table.Vpos.ne']
  linear_combination -m*hx.table.inner
theorem depth':HasDerivAt (depth p ∘ f) 0 0:=by
  apply ((hf.lam'.pow 2).mul (hf.high'.sub hf.low')).congr_deriv
  dsimp only [comp_apply,Pi.pow_apply,Pi.sub_apply];rw [hf.val];ring
theorem room':HasDerivAt (room p ∘ f) (m*(lam p x)^2*hx.table.M) 0:=by
  apply ((hf.lam'.pow 2).neg.mul hf.high').congr_deriv
  dsimp only [comp_apply,Pi.pow_apply,Pi.neg_apply];rw [hf.val];ring
end Moves
end Chambers.Skies.Median.Jet.Patch