import LagunaFloe261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
open Lagoon (Bar)
def forge (a:Sheet):Bar:=Bar.read a.w a.helm.α a.u a.v
variable {a:Sheet}
namespace Plateau
variable (h:a.Plateau)
include h
theorem z:0<a.helm.α:=div_pos (sub_pos.mpr h.wn) h.live.2.2
theorem ca:ContinuousAt forge a:=by
  have hz:=h.cα
  have hv:=sub_ne_zero.mpr (h.2.2.1.trans one_pos).ne
  have hu:=sub_ne_zero.mpr (h.un.trans one_pos).ne
  have hm:=mul_ne_zero h.z.ne' hu
  have hn:=mul_ne_zero h.z.ne' hv
  unfold forge Bar.read;fun_prop
theorem area:a.forge.M=a.q*(1-a.w):=by
  have ht:a.ω^2=a.Δ:=Real.sq_sqrt h.pos.le
  have hw:=sub_ne_zero.mpr h.wn.ne'
  have hu:=sub_ne_zero.mpr (h.un.trans one_pos).ne
  have hv:=sub_ne_zero.mpr (h.2.2.1.trans one_pos).ne
  have hz:a.ω≠0:=(Real.sqrt_pos.mpr h.pos).ne'
  change (1-a.w)/((1-a.w)/a.ω*(a.u-1))*((1-a.w)/((1-a.w)/a.ω*(a.v-1)))=_
  field_simp
  unfold Δ at ht;linarith only [ht]
theorem restore:a.forge.splitSh=a:=by
  have hw:=sub_ne_zero.mpr h.wn.ne'
  have hu:=sub_ne_zero.mpr (h.un.trans one_pos).ne
  have hv:=sub_ne_zero.mpr (h.2.2.1.trans one_pos).ne
  have hz:=h.z
  rw [Bar.splitSh,Bar.q,h.area]
  unfold Bar.pole Bar.m Bar.n Bar.r Bar.z forge Bar.read
  dsimp only
  have he (x:ℝ) (hx:x-1≠0):1+(1-a.w)/(a.helm.α*((1-a.w)/(a.helm.α*(x-1))))=x:=by field_simp;ring
  rw [he _ hu,he _ hv,mul_div_cancel_right₀ _ hw];rfl
theorem color:a.forge.white ∧ a.forge.m<0:=by
  have ht:=sub_pos.mpr h.wn
  have hm:a.forge.m<0:=div_neg_of_pos_of_neg ht (mul_neg_of_pos_of_neg h.z (sub_neg.mpr (h.un.trans one_pos)))
  refine ⟨⟨⟨h.wp,h.wn,h.z,?_,?_⟩,?_⟩,hm⟩
  · rw [h.area];exact mul_lt_of_lt_one_left ht h.1.2
  · exact (mul_neg_of_pos_of_neg h.z hm).trans (add_pos h.wp (h.area.symm ▸ mul_pos h.1.1 ht))
  have hz:=h.z.ne'
  have hn:=sub_neg.mpr (h.2.2.1.trans one_pos)
  have hb: -a.forge.z*a.forge.n=(1-a.w)/(1-a.v):=by
    change -a.helm.α*((1-a.w)/(a.helm.α*(a.v-1)))=_
    field_simp [hn.ne,sub_ne_zero.mpr (h.2.2.1.trans one_pos).ne'];ring
  rw [hb]
  exact div_lt_self ht (by linarith only [h.2.2.1])
theorem common:a.forge.base=a.helm.model:=by
  have hv:=h.color
  have hm:=hv.2
  have hw:=h.area
  have hn:a.forge.n≠0:=right_ne_zero_of_mul (hw.trans_ne (mul_ne_zero h.1.1.ne' (sub_ne_zero.mpr h.wn.ne')))
  apply Bar.model (X:=a.forge) h.live rfl rfl _ hw.symm
  change a.helm.α*(a.P*a.w+a.B)/a.w=a.forge.D
  let X:=a.forge
  have ht:X.splitSh=a:=h.restore
  have hu:a.P=1+2*X.q:=congrArg P ht.symm
  have hb:a.B=1+2*X.q-X.q*(1+X.pole X.m+X.pole X.n+X.r):=congrArg B ht.symm
  rw [hu,hb]
  change X.z*((1+2*X.q)*X.r+(1+2*X.q-X.q*(1+X.pole X.m+X.pole X.n+X.r)))/X.r=X.D
  have h₁:X.m≠0:=hm.ne;have h₂:X.n≠0:=hn
  have h₃:X.z≠0:=h.z.ne';have h₄:X.r≠0:=h.wp.ne';have h₅:1-X.r≠0:=sub_ne_zero.mpr h.wn.ne'
  unfold Bar.q Bar.D Bar.M Bar.pole;field_simp;ring
end Plateau
theorem Side.proper (h:a.Side):a.forge.proper:=by
  have hp:=h.good.plateau h.2
  have ht:=hp.color
  refine ⟨ht.1,?_,ht.2⟩
  have hz:=sub_pos.mpr h.2.2.2
  have hm:=h.z
  have hn:=sub_pos.mpr (h.split.1.trans one_pos)
  have hv:(1-a.w)/(a.helm.α*(1-a.u))<(1-a.w)/(a.helm.α*(1-a.v)):=by gcongr;exact h.good.2.1
  change (1-a.w)/(a.helm.α*(a.v-1))<(1-a.w)/(a.helm.α*(a.u-1))
  rw [←neg_sub 1 a.v,←neg_sub 1 a.u,mul_neg,mul_neg,_root_.div_neg,_root_.div_neg]
  exact neg_lt_neg hv
theorem Frozen.spark (h:a.Frozen f):a.forge.spark f:=by
  refine h.1.ca.tendsto.frequently (h.2.2.2.2.mono ?_)
  rintro b ⟨hb,hh⟩
  refine ⟨hb.1.proper,?_⟩
  rw [(hb.1.good.plateau hb.1.2).restore];exact ⟨hb,hh⟩
end Sheet
end Chambers.Sct.Inlet
