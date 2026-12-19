import LagoonAir261

/-! Local coordinates on the weak secants. The classifying map
    is polynomial in the shape and the tracked angular slope. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon
abbrev Keel:=Plane×Plane
namespace Keel
variable (X:Keel)
def κ:=X.1.1
def d:=X.1.2
def z:=X.2.1
def B:=X.2.2
def A:=1+X.κ-2*X.B
def C:=X.z*(X.κ-3*X.B+X.d*X.z-X.z^2)
def base:Base:=(((X.A,X.B),(X.d+X.C,X.d)),0)
def L:=1+2*X.z^2-X.d*X.z-X.A
def Q:=(-X.z^2+X.d*X.z-X.B)/X.L
def r:=(1+X.z^2)/(1+X.z^2-X.L)
def omega:=(1-X.r)/X.z
def beta:=X.r*(X.d/X.z-(1+2*X.Q))
def S:=((1+X.Q)*(1+X.r)-X.r*X.d/X.z)/X.Q
def J:=(1-X.r)/(X.Q*X.z^2)
def gap:=(X.S-2)^2-4*X.J
def i:=(X.S-Real.sqrt X.gap)/2
def w:=(X.S+Real.sqrt X.gap)/2
def decode (b:Bool):Tank:=(((X.Q,if b then X.i else X.r),(if b then X.r else X.i,X.w)),(X.z,X.d))
def of (e:Sec):Keel:=((e.κ,e.d),(e.α,e.B))
theorem unpack (b:Bool):(X.decode b).r b=X.r ∧ (X.decode b).i b=X.i:=by cases b<;>exact ⟨rfl,rfl⟩
theorem root:X.base.cubic X.z=0:=by unfold Base.cubic base Base.a Base.b Base.h Base.d A C;ring
theorem index:Glide.K X.base=X.κ:=by unfold Glide.K base Base.a Base.b A;ring
theorem plus:X.i+X.w=X.S:=by unfold i w;ring
theorem times (hs:0≤X.gap):(X.i-1)*(X.w-1)=X.J:=by
  have he:=Real.sq_sqrt hs
  unfold i w gap at *;linear_combination -he/4
@[fun_prop] theorem ck:Continuous κ:=continuous_fst.fst
@[fun_prop] theorem cd:Continuous d:=continuous_fst.snd
@[fun_prop] theorem cz:Continuous z:=continuous_snd.fst
@[fun_prop] theorem cb:Continuous B:=continuous_snd.snd
@[fun_prop] theorem ca:Continuous A:=by unfold A;fun_prop
@[fun_prop] theorem cc:Continuous C:=by unfold C;fun_prop
@[fun_prop] theorem cl:Continuous L:=by unfold L;fun_prop
@[fun_prop] theorem cbase:Continuous base:=by unfold base;fun_prop
structure Sound:Prop where
  idx:X.L≠0
  denom:1+X.z^2-X.L≠0
  z:X.z≠0
  q:X.Q≠0
  gap:0<X.gap
  omega:0<X.omega
variable {X}
theorem Sound.cr (h:X.Sound):ContinuousAt r X:=by have:=h.denom;unfold r;fun_prop
theorem Sound.cq (h:X.Sound):ContinuousAt Q X:=by have:=h.idx;unfold Q;fun_prop
theorem Sound.cs (h:X.Sound):ContinuousAt S X:=by have:=h.cr;have:=h.cq;have:=h.z;have:=h.q;unfold S;fun_prop
theorem Sound.cj (h:X.Sound):ContinuousAt J X:=by
  have:=h.cr;have:=h.cq;have:=mul_ne_zero h.q (pow_ne_zero 2 h.z);unfold J;fun_prop
theorem Sound.cg (h:X.Sound):ContinuousAt Keel.gap X:=by have:=h.cs;have:=h.cj;unfold Keel.gap;fun_prop
theorem Sound.co (h:X.Sound):ContinuousAt Keel.omega X:=by have:=h.cr;have:=h.z;unfold Keel.omega;fun_prop
theorem Sound.cont (h:X.Sound) (b:Bool):ContinuousAt (fun X:Keel=>X.decode b) X:=by
  have:=h.cq;have:=h.cr;have:=h.cs;have:=h.cg
  cases b <;> simp [decode,i,w] <;>fun_prop
theorem Sound.near (h:X.Sound):∀ᶠ Y in 𝓝 X,Y.Sound:=by
  have hc:Continuous (fun X:Keel=>1+X.z^2-X.L):=by fun_prop
  filter_upwards [cl.continuousAt.eventually_ne h.idx,hc.continuousAt.eventually_ne h.denom,
    cz.continuousAt.eventually_ne h.z,h.cq.eventually_ne h.q,h.cg.eventually_const_lt h.gap,h.co.eventually_const_lt h.omega] with Y h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
variable (e:Sec)
theorem fromA:(of e).A=e.A:=by unfold A of κ B Sec.κ Glide.K Sec.model Base.a Base.b;ring
theorem fromC:(of e).C=e.C:=by
  unfold C of κ B d z Sec.κ Glide.K Sec.model Base.a Base.b Sec.C Sec.B;ring
theorem fromL:(of e).L=e.idx:=by rw [L,fromA];unfold Sec.A of z d;ring
theorem fromBase:(of e).base=e.model:=by rw [base,fromA,fromC,add_comm];rfl
end Keel
namespace Sec.Live
variable {e:Sec} (h:e.Live)
include h
theorem idx_ne:e.idx≠0:=mul_ne_zero (neg_ne_zero.mpr h.nm) (by positivity)
theorem denom:(1+e.α^2-e.idx)*e.r=1+e.α^2:=by unfold idx;linear_combination (1+e.α^2)*h.scale
theorem from_den:1+(Keel.of e).z^2-(Keel.of e).L≠0:=by
  rw [Keel.fromL]
  exact left_ne_zero_of_mul (h.denom.trans_ne (by positivity))
theorem from_r:(Keel.of e).r=e.r:=(div_eq_iff h.from_den).mpr (by rw [Keel.fromL,mul_comm];exact h.denom.symm)
theorem from_q:(Keel.of e).Q=e.q:=by
  rw [Keel.Q,Keel.fromL]
  apply (div_eq_iff h.idx_ne).mpr
  change -e.α^2+e.d*e.α-e.B=_
  unfold B;ring
theorem from_o:(Keel.of e).omega=e.ω:=by
  rw [Keel.omega,h.from_r];exact (div_eq_iff h.na).mpr (by rw [mul_comm];exact h.radii.symm)
theorem parts {i w:ℝ} (he:e.Roots i w) (hq:e.q≠0):
    (Keel.of e).S=i+w ∧ (Keel.of e).J=(i-1)*(w-1):=by
  rw [Keel.S,Keel.J,h.from_r,h.from_q,show (Keel.of e).z=e.α from rfl,show (Keel.of e).d=e.d from rfl]
  constructor <;> field_simp [h.na]
  · linarith only [he.2]
  linarith only [he.1]
theorem sounds {i w:ℝ} (he:e.Roots i w) (hq:e.q≠0) (hi:i<w):
    (Keel.of e).Sound ∧ (Keel.of e).i=i ∧ (Keel.of e).w=w:=by
  obtain ⟨hs,hj⟩:=h.parts he hq
  have hv:(Keel.of e).gap=(w-i)^2:=by rw [Keel.gap,hs,hj];ring
  refine ⟨⟨(Keel.fromL e).trans_ne h.idx_ne,h.from_den,h.na,h.from_q.trans_ne hq,hv.symm ▸ sq_pos_of_pos (sub_pos.mpr hi),
    h.from_o.symm ▸ h.2.2⟩,?_⟩
  rw [Keel.i,Keel.w,hs,hv,Real.sqrt_sq (sub_nonneg.mpr hi.le)]
  constructor<;>ring
theorem ckeel:ContinuousAt Keel.of e:=by
  have hc:=h.model_cont
  have hv:ContinuousAt Sec.B e:=hc.fst.fst.snd
  have hi:ContinuousAt κ e:=hc.fst.fst.fst.add (continuousAt_const.mul hv) |>.sub continuousAt_const
  exact (hi.prodMk h.d_cont).prodMk (h.tilt_cont.prodMk hv)
end Sec.Live
end Lagoon
end Chambers.Sct.Inlet
