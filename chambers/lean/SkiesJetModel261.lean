import SkiesJetBridge261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Jet
open Chambers.Affine Wheel Trine
namespace Table
variable (P:Table) {C:ℝ}
def model (C:ℝ):=cut P.k C (C*P.v) (C*P.b) (C*P.a)
def zoomA (C:ℝ):Matrix2:=((C,0),(0,1/C))
def castM (C:ℝ):=compose (zoomA C) P.map
theorem pos (hc:0<C) : (P.model C).Roots:=by
  refine ⟨?_,?_,?_,hc,mul_pos hc P.side⟩
  · change 1<P.p+1;linarith only [P.power]
  · exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_pos.mp P.xab) hc) C
  exact lt_add_of_pos_right C (mul_pos hc P.bpos)
theorem weak (hc:0<C):Weak (P.model C):=cut_weak (P.pos hc)
theorem idH (h:P.Aligned) (hc:0<C):Median.H (P.model C)=C*P.H:=by
  have he:=H_val (P.pos hc)
  unfold model at he
  rw [cut_a,cut_b] at he
  apply mul_left_cancel₀ P.rpos.ne'
  have ht:rise (P.model C)=P.r:=P.re.symm
  change rise (P.model C)*Median.H (P.model C)=P.k*(C*P.a+C*P.b-(C+C*P.v))-2*C at he
  rw [ht] at he
  unfold Aligned T c k r at *
  linear_combination he-C*h
theorem idL (h:P.Aligned) (hc:0<C):Median.L (P.model C)=P.L:=by
  rw [Median.L,P.idH h hc]
  unfold J model;rw [cut_a,cut_b]
  change _*(1/(C*P.b)-(P.k-1)/C-1/(C+C*P.v)+1/(C*P.a))-1=_
  rw [show C+C*P.v=C*P.c by unfold c;ring]
  unfold L k V S;field_simp [P.apos.ne',P.bpos.ne',P.cpos.ne'];ring
theorem opened (hc:0<C):P.Opened ↔ 0<J (P.model C):=by
  unfold Opened z J model;rw [cut_b]
  change P.b/P.B/P.c<1-P.k*(P.b/P.B) ↔ 0<1/(C*P.b)-(P.k-1)/C-1/(C+C*P.v)
  rw [show C+C*P.v=C*P.c by unfold c;ring]
  have hb:=P.bpos;have ha:=P.big;have ht:=P.cpos
  field_simp
  unfold b;constructor <;> intro he <;>linarith only [he]
theorem coords (C:ℝ):(P.model C).A=C*P.A ∧ (P.model C).B=C*P.B:=by
  unfold model cut a b;constructor <;>ring
theorem idD (hc:0<C):det (P.model C).f (P.model C).q=C^2*(P.k*P.V):=by
  apply mul_left_cancel₀ (pow_ne_zero 2 hc.ne')
  change (P.model C).C^2*_=_
  rw [(P.pos hc).dq,Data.shapeQ,(P.coords C).1,(P.coords C).2]
  unfold model cut V a b c;ring
theorem idM (h:P.Aligned) (C:ℝ):(P.model C).m= -C^2*(P.r*P.h):=by
  rw [P.he h];unfold model cut Data.m Data.N a b;ring

theorem simple_core {w:Data} (hu:w.Roots) :
    core w=![0,core w 1,core w 2,w.k,w.m,-w.k*w.A*w.B*w.C*w.v,0,1/w.C,-w.C,0,1,0]:=by
  unfold core Tests.recenter
  rw [w.zenith,show w.original.q=w.k from hu.k_id,show w.original.B=w.m from hu.shear,
    show w.original.C= -w.k*w.A*w.B*w.C*w.v from hu.end_id]
  rfl
theorem core_time {f:Coeff} {a b k W:ℝ} (hc:0<C) (ht:tr f 0=0) (hd:det f 0=C^2*W)
    (h:f=![0,f 1,f 2,k,a,b,0,1/C,-C,0,1,0]):
    f=![0,C,-C^3*(W+1),k,a,b,0,1/C,-C,0,1,0]:=by
  rw [h] at ht hd ⊢
  simp [tr,det] at ht hd
  have ha:f 1=C:=by linarith only [ht]
  rw [ha] at hd ⊢
  rw [show f 2= -C^3*(W+1) by field_simp at hd;linarith only [hd]]
theorem centered (h:P.Aligned) (hc:0<C):
    core (P.model C)=![0,C,-C^3*(P.k*P.V+1),P.k,-C^2*(P.r*P.h),-C^4*(P.k*P.A*P.B*P.v),0,1/C,-C,0,1,0]:=by
  have hu:=P.pos hc
  have hf:=core_time hc ((track hu).1.trans (P.weak hc)) ((track hu).2.trans (P.idD hc)) (simple_core hu)
  rw [P.idM h C,(P.coords C).1,(P.coords C).2] at hf
  change core (P.model C)=![0,C,-C^3*(P.k*P.V+1),P.k,-C^2*(P.r*P.h),
    -P.k*(C*P.A)*(C*P.B)*C*(C*P.v),0,1/C,-C,0,1,0] at hf
  rwa [show -P.k*(C*P.A)*(C*P.B)*C*(C*P.v)= -C^4*(P.k*P.A*P.B*P.v) by ring] at hf
theorem cast (h:P.Aligned) (hc:0<C):Bridge (P.castM C) (C*P.w) P.sec.W (core (P.model C)):=by
  have he:0<determinant (P.castM C):=by
    rw [castM,det_comp];apply mul_pos _ P.mp;simp [zoomA,determinant,wedge,hc.ne']
  refine ⟨he,mul_pos hc P.wp,Binest.push_vel he.ne' ?_⟩
  have hg (x:Plane):vel (core (P.model C)) (act (zoomA C) x)=C • act (zoomA C) (P.rawF x):=by
    rw [P.centered h hc]
    ext <;>simp [vel,hom,act,zoomA,rawF,raw] <;>field_simp <;>ring
  intro x;rw [add_zero,castM,act_comp,hg,P.eqn h,act_scale,smul_smul,scaled_speed,act_scale,act_comp]
end Table
end Chambers.Skies.Median.Jet