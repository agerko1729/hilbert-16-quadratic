import InletProject261
import ShoalSign261

/-! Marked chart for the three-direction sector. The horizontal
    shear is the trace. The remaining coordinates are the leading
    ratio and the three reciprocal equilibrium heights. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}


abbrev Sheet:=Plane×Plane
namespace Sheet
variable (a:Sheet)
def q:=a.1.1
def u:=a.1.2
def v:=a.2.1
def w:=a.2.2
def B:=1+2*a.q-a.q*(1+a.u+a.v+a.w)
def C:=a.q*a.u*a.v*a.w
def Δ:=a.q*(1-a.u)*(1-a.v)*(1-a.w)
def cap:=Real.sqrt (4*a.Δ)
def F (t:ℝ):Coeff:=![0,1+t,-1-t-a.Δ,a.q,a.B+t,a.C,0,1,-1,0,1,0]
def Valid:=a.q∈Ioo 0 1 ∧ a.u<a.v ∧ a.v<a.w ∧ 0<a.C ∧ 0<a.Δ
def poles:Set ℝ:={1,a.u,a.v,a.w}
def prod (x:ℝ):=(x-1)*(x-a.u)*(x-a.v)*(x-a.w)
def slope (x:ℝ):=(x-a.u)*(x-a.v)*(x-a.w)+(x-1)*((x-a.v)*(x-a.w)+(x-a.u)*(x-a.w)+(x-a.u)*(x-a.v))
def point (x:ℝ):Plane:=(1-x,1/x-1)
def atTrace (x t:ℝ):=(1-x)*((1+2*a.q)*x+a.B)+t
theorem cont:Continuous (fun z:Sheet×ℝ=>z.1.F z.2):=by
  apply continuous_pi
  intro i;fin_cases i <;> simp [F,Δ,q,u,v,w,B,C] <;>fun_prop
theorem continuous:Continuous a.F:=cont.comp (continuous_const.prodMk continuous_id)
theorem mark (t:ℝ):vel (a.F t) 0=0 ∧ tr (a.F t) 0=t ∧ det (a.F t) 0=a.Δ:=by
  simp [F,vel,hom,tr,det];ring
theorem transverse (t:ℝ) (p:Plane):(vel (a.F t) p).2=1-(1-p.1)*(1+p.2):=by
  simp [F,vel,hom];ring
theorem shift (t s:ℝ):Shift (a.F t) (a.F s) (s-t):=by
  intro p;ext <;>simp [F,vel,hom] <;>ring
theorem at_point (t:ℝ) (h:x≠0):vel (a.F t) (point x)=(a.q*a.prod x/x^2,0):=by
  ext <;>simp [vel,hom,F,point,prod,B,C,Δ] <;>field_simp <;>ring
theorem tr_point (t:ℝ) (h:x≠0):tr (a.F t) (point x)*x=a.atTrace x t:=by
  simp [F,point,tr,atTrace];field_simp;ring
theorem det_point (t:ℝ) (h:x≠0):det (a.F t) (point x)*x^2=a.q*(a.slope x*x-2*a.prod x):=by
  simp [F,point,det,slope,prod,Δ,B,C];field_simp;ring
theorem prod_eq (x:ℝ):a.prod x=0 ↔ x∈a.poles:=by simp [prod,poles,mul_eq_zero,sub_eq_zero,or_assoc]
theorem read (h:vel (a.F t) p=0):1-p.1≠0 ∧ point (1-p.1)=p:=by
  have he:=a.transverse t p
  rw [h,Prod.snd_zero] at he
  have hd:(1-p.1)*(1+p.2)=1:=by linarith only [he]
  have hn:=left_ne_zero_of_mul (hd.trans_ne one_ne_zero)
  refine ⟨hn,Prod.ext (by simp [point]) ?_⟩
  change 1/(1-p.1)-1=p.2
  rw [sub_eq_iff_eq_add,div_eq_iff hn];linarith only [hd]
namespace Valid
variable {a} (h:a.Valid)
include h
theorem range (t:ℝ):Sct.Face (a.F t):=by
  apply horizontal (a.mark t).1 rfl one_pos h.1.1 h.1.2 one_pos h.2.2.2.1
  · simpa [F] using h.2.2.2.1
  simp [F]
theorem pos:0<a.Δ:=h.2.2.2.2
theorem size:0<a.cap:=Real.sqrt_pos.mpr (mul_pos (by norm_num) h.pos)
theorem radius:a.cap^2=4*a.Δ:=Real.sq_sqrt (mul_nonneg (by norm_num) h.pos.le)
theorem rotor (ht:t^2<4*a.Δ):Rotor (a.F t):=by
  have he:=a.mark t
  have hf:Node.Focus (jac (a.F t) 0):=by rw [Node.Focus,trace_jac,determinant_jac,he.2.1,he.2.2];exact ht
  exact ⟨he.1,fun _ hn=>pos_of_mul_pos_right (hf.sign hn) (by simp [jac,F])⟩
theorem root (he:vel (a.F t) p=0):1-p.1∈a.poles:=by
  obtain ⟨hn,hr⟩:=a.read he
  have hh:=a.at_point t hn
  rw [hr,he] at hh
  have hc:a.q*a.prod (1-p.1)/(1-p.1)^2=0:=congrArg Prod.fst hh.symm
  exact (a.prod_eq _).mp ((mul_eq_zero.mp ((div_eq_zero_iff.mp hc).resolve_right (pow_ne_zero _ hn))).resolve_left h.1.1.ne')
end Valid
end Sheet

end Chambers.Sct.Inlet
