import InletAdvance261

/-! A negative sample of the residual on the passive side
    gives strict splitting by three applications of the IVT. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Rectangle
variable {q b c d u v w:ℝ}
def residual (q b c d x:ℝ):=(1-x)*(q*x^2+(b-1)*x+c)-d*x
theorem sample (a:Sheet) (x:ℝ):residual a.q a.B a.C a.Δ x=a.q*(a.u-x)*(a.v-x)*(a.w-x):=by
  unfold residual Sheet.B Sheet.C Sheet.Δ;ring
theorem large (hq:0<q) (hc:0<c) (hd:0<d) (hx:x<0):∃y<x,0<residual q b c d y:=by
  let y:=x-1-|b-1|/q
  have hy:y<x:=by unfold y;linarith only [div_nonneg (abs_nonneg (b-1)) hq.le]
  have hy':q*y+b-1<0:=by
    have he:q*y=q*x-q-|b-1|:=by unfold y;field_simp
    linarith only [he,hq,mul_neg_of_pos_of_neg hq hx,le_abs_self (b-1)]
  have h₁:0<1-y:=by linarith only [hy,hx]
  have h₂:0<q*y^2+(b-1)*y+c:=by linarith only [mul_pos_of_neg_of_neg hy' (hy.trans hx),hc]
  exact ⟨y,hy,sub_pos.mpr ((mul_neg_of_pos_of_neg hd (hy.trans hx)).trans (mul_pos h₁ h₂))⟩
private theorem same (h₁:u<v) (h₂:v<w)
    (hu:(1-u)*(b*u+c)-d*u=0) (hv:(1-v)*(b*v+c)-d*v=0) (hw:(1-w)*(b*w+c)-d*w=0):
    b=0 ∧ c=0 ∧ d=0:=by
  have sec (x y:ℝ) (h:x<y) (hx:(1-x)*(b*x+c)-d*x=0) (hy:(1-y)*(b*y+c)-d*y=0):b*(1-x-y)-c-d=0:=by
    have he:(x-y)*(b*(1-x-y)-c-d)=0:=by linear_combination hx - hy
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr h.ne)
  have ha:=sec _ _ h₁ hu hv
  have hb:=sec _ _ h₂ hv hw
  have he:b*(w-u)=0:=by linarith only [ha,hb]
  have hq: b=0:=(mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr (h₁.trans h₂).ne')
  have hr:c=0:=by rw [hq] at ha hu;linear_combination hu - u*ha
  exact ⟨hq,hr,by rw [hq,hr] at ha;linarith only [ha]⟩

theorem split_of_sample (hq:q∈Ioo 0 1) (hc:0<c) (hd:0<d) (hx:x<0) (hr:residual q b c d x<0):
    ∃a:Sheet,a.Valid ∧ a.Split ∧ a.q=q ∧ a.B=b ∧ a.C=c ∧ a.Δ=d:=by
  let F:=residual q b c d
  have hh:Continuous F:=by unfold F residual;fun_prop
  have hz:0<F 0:=by simpa [F,residual]
  have ho:F 1<0:=by simpa [F,residual]
  obtain ⟨y,hy,hp⟩:=large (b:=b) hq.1 hc hd hx
  obtain ⟨u,hu,he⟩:=intermediate_value_Ioo' hy.le hh.continuousOn ⟨hr,hp⟩
  obtain ⟨v,hv,hf⟩:=intermediate_value_Ioo hx.le hh.continuousOn ⟨hr,hz⟩
  obtain ⟨w,hw,hg⟩:=intermediate_value_Ioo' zero_le_one hh.continuousOn ⟨ho,hz⟩
  let a:Sheet:=((q,u),(v,w))
  have h₁:=hu.2.trans hv.1
  have h₂:=hv.2.trans hw.1
  have diff (z:ℝ) (he:F z=0) (hk:z=u ∨ z=v ∨ z=w):(1-z)*((a.B-b)*z+(a.C-c))-(a.Δ-d)*z=0:=by
    have hm:residual q a.B a.C a.Δ z=0:=by
      rw [show q=a.q from rfl,sample]
      rcases hk with rfl|rfl|rfl <;> simp [a,Sheet.u,Sheet.v,Sheet.w]
    unfold F residual at he
    unfold residual at hm
    linear_combination hm-he
  obtain ⟨hB,hC,hD⟩:=same h₁ h₂ (diff _ he (.inl rfl)) (diff _ hf (.inr (.inl rfl))) (diff _ hg (.inr (.inr rfl)))
  simp only [sub_eq_zero] at hB hC hD
  exact ⟨a,⟨hq,h₁,h₂,hC.symm ▸ hc,hD.symm ▸ hd⟩,⟨hv.2,hw⟩,rfl,hB,hC,hD⟩
end Rectangle
end Chambers.Sct.Inlet
