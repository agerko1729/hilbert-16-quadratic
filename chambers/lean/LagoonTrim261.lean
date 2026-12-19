import LagoonSurf261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon.Bar.Break
variable {a j:ℝ}
def A' (a t:ℝ):=a+da a*t
def J' (a j t:ℝ):=j+dj a j*t
def swerve (a j t:ℝ):=rail (A' a t) (J' a j t) 0
theorem initial:swerve a j 0=rail a j 0:=by simp [swerve,A',J']
theorem derivative (ha:3<a) (hj:0<j):
    HasDerivAt (base ∘ swerve a j) (E a j) 0:=by
  have h₁:HasDerivAt (A' a) (da a) 0:=by unfold A';simpa only [mul_one] using ((hasDerivAt_id' 0).const_mul (da a)).const_add a
  have h₂:HasDerivAt (J' a j) (dj a j) 0:=by unfold J';simpa only [mul_one] using ((hasDerivAt_id' 0).const_mul (dj a j)).const_add j
  have hz:1<A' a 0:=by simp [A'];linarith only [ha]
  have ht:0<J' a j 0:=by simpa [J'] using hj
  have hu:base ∘ swerve a j =ᶠ[𝓝 0] fun t=>P (A' a t) (J' a j t):=by
    filter_upwards [h₁.continuousAt.eventually_const_lt hz,h₂.continuousAt.eventually_const_lt ht] with t h₃ h₄
    exact endpoint h₃ h₄
  have hh:=((h₁.prodMk (h₁.mul (h₂.pow 2))).prodMk
    (((h₁.const_mul 2).mul h₂).prodMk ((h₁.const_add 1).mul h₂))).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))
  apply (hh.congr_of_eventuallyEq hu).congr_deriv
  simp [E,A',J',da,dj];constructor <;>(try constructor) <;>ring
theorem move (ha:3<a) (hj:0<j) (ho:(field f).cycles.encard=1) (he:(rail a j 0).edge f):
    ∃b k,3<b ∧ b<a ∧ j<k ∧ b*k<a*j ∧ (rail b k 0).edge f:=by
  have hm:1<a:=by linarith only [ha]
  have hr:=Span.zero hm hj
  have hd:DifferentiableAt ℝ (swerve a j) 0:=by
    unfold swerve rail deck tilt A' J'
    simp only [mul_zero,sub_zero,zero_pow (by decide:2≠0),add_zero,one_pow,mul_one]
    have hv:a+da a*0≠0:=by simp;linarith only [ha]
    fun_prop
  have hp:=arc ((endpoint hm hj).symm ▸ pressure ha hj) hr.clear
    ((endpoint hm hj).symm ▸ (air ha hj).merit) ho he initial hd (derivative ha hj)
  have hc:Continuous (A' a):=by unfold A';fun_prop
  have ht:3<A' a 0:=by simpa [A'] using ha
  obtain ⟨t,ht,h₁,h₂⟩:=(eventually_mem_nhdsWithin.and (hp.and
    ((hc.continuousAt.eventually_const_lt ht).filter_mono nhdsWithin_le_nhds))).exists
  have hv:0<t:=ht
  have h₃:da a<0:=mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr hm)) hr.pos
  have h₄:0<dj a j:=mul_pos (by linarith only [ha]) hj
  refine ⟨A' a t,J' a j t,h₂,add_lt_of_neg_right _ (mul_neg_of_neg_of_pos h₃ hv),
    lt_add_of_pos_right _ (mul_pos h₄ hv),?_,h₁ ⟨le_rfl,le_rfl⟩⟩
  have heq:A' a t*J' a j t=a*j-a^2*j*t+da a*dj a j*t^2:=by unfold A' J' da dj;ring
  rw [heq]
  have h₅:0<a^2*j*t:=by have:=hr.pos;positivity
  linarith only [h₅,mul_nonpos_of_nonpos_of_nonneg (mul_neg_of_neg_of_pos h₃ h₄).le (sq_nonneg t)]
def pad (a j:ℝ):Set Plane:=Icc 3 a ×ˢ Icc j (a*j) ∩ {x|x.1*x.2≤a*j}
theorem pad_in (ha:3≤s) (hb:s≤a) (hj:0<j) (ht:j≤t) (hk:s*t≤a*j):(s,t)∈pad a j:=by
  refine ⟨⟨⟨ha,hb⟩,ht,?_⟩,hk⟩
  exact (le_mul_of_one_le_left (hj.trans_le ht).le (by linarith only [ha])).trans hk
theorem trim (ha:3<a) (hj:0<j) (ho:(field f).cycles.encard=1) (he:(rail a j 0).edge f):
    Sheet.HighHeat f ∨ Sheet.LowHeat f:=by
  let T:=pad a j
  have hc:IsCompact T:=(isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le (continuous_fst.mul continuous_snd) continuous_const)
  have hk:CompactSpace T:=isCompact_iff_compactSpace.mp hc
  let L:=fun x:T=>rail x.val.1 x.val.2 0
  have hl:Continuous L:=by
    have hs:∀x:T,x.val.1≠0:=by intro x;linarith only [x.property.1.1.1]
    simp only [L,rail,deck,tilt,mul_zero,sub_zero,zero_pow (by decide:2≠0),add_zero,one_pow,mul_one];fun_prop
  let W:=L ⁻¹' {X:Bar|X.edge f}
  have hw:IsCompact W:=((closed f).preimage hl).isCompact
  obtain ⟨z,hz,hm⟩:=hw.exists_isMinOn ⟨⟨(a,j),pad_in ha.le le_rfl hj le_rfl le_rfl⟩,he⟩ continuous_subtype_val.fst.continuousOn
  have hu:=z.property.1.1
  have hv:=z.property.1.2.1
  have h₂:=hj.trans_le hv
  rcases hu.1.eq_or_lt with hh|hh
  · have ht:=Span.zero (a:=z.val.1) (by linarith only [hh]) h₂
    apply ht.heat _ _ hz
    · rw [ht.form,sign_tag,dry,←hh];ring
    simp only [drift,tilt,←hh];simp;positivity
  obtain ⟨b,k,h₁,h₃,h₄,h₅,h₆⟩:=move hh h₂ ho hz
  let y:T:=⟨(b,k),pad_in h₁.le (h₃.le.trans hu.2) hj (hv.trans h₄.le) (h₅.le.trans z.property.2)⟩
  exact (h₃.not_ge (hm (show y∈W from h₆))).elim
end Lagoon.Bar.Break
end Chambers.Sct.Inlet
