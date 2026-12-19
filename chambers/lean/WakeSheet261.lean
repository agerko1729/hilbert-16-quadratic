import WakeForm261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Wake
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {w:Site→Plane} {x y z:ℝ} {c:Knot v}

open Inlet (Sheet)
variable {a:Sheet} {p:Params}

namespace Form
theorem poles (h:Shore v):∃ x y z:ℝ,x<y ∧ y< -(decode v).A ∧ z∈Ioo 0 1 ∧
    H (decode v) x=0 ∧ H (decode v) y=0 ∧ H (decode v) z=0:=by
  let p:=decode v
  have hp:p.indefinite:=h.high.mode
  have hq:=hp.2.2.1
  have hA:=hp.1
  have hb:=base hp
  have hc:=top hp
  have hs:=signs h.high h.weak
  change 0<d p ∧ 0<1+d p-B p+C p at hs
  have hx:H p 0<0:=by simp [H,hc]
  have hy:0<H p 1:=by unfold H;linarith only [hs.1]
  have hh:Continuous (H p):=by unfold H;fun_prop
  obtain ⟨z,hz,he⟩:=intermediate_value_Ioo zero_le_one hh.continuousOn ⟨hx,hy⟩
  have ht:H p (-p.A)<0:=by
    have hg:=identity hp h.weak (neg_ne_zero.mpr hA.ne')
    rw [div_neg,div_self hA.ne'] at hg
    apply neg_of_mul_pos_right _ (show -p.A-1≤0 by linarith only [hA])
    rw [←hg];exact mul_pos (mul_pos (sq_pos_of_ne_zero (neg_ne_zero.mpr hA.ne')) (sq_pos_of_pos (high hp))) (h.high.low le_rfl)
  obtain ⟨t,ht',hg⟩:=h.wet
  let r:=p.A/t
  have h₁:r< -p.A:=by
    have hv: -1<t:=lt_of_not_ge fun hu=>hg.not_gt (h.high.low hu)
    apply (div_lt_iff_of_neg ht').mpr
    linarith only [mul_lt_mul_of_pos_left hv hA]
  have h₂:r<0:=h₁.trans (neg_neg_of_pos hA)
  have hu:0<H p r:=by
    have hi:=identity hp h.weak h₂.ne
    rw [show p.A/r=t by unfold r;field_simp] at hi
    apply pos_of_mul_neg_right _ (show r-1≤0 by linarith only [h₂])
    rw [←hi];exact mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_ne_zero h₂.ne) (sq_pos_of_pos (high hp))) hg
  let s:=r-B p/p.q
  have hv:s<r:=sub_lt_self _ (div_pos hb hq)
  have hr:H p s<0:=by
    have hg:p.q*s+B p-1-p.q<0:=by
      unfold s;rw [mul_sub,mul_div_cancel₀ _ hq.ne'];linarith only [hq,mul_neg_of_pos_of_neg hq h₂]
    unfold H
    linarith only [hc,mul_nonpos_of_nonpos_of_nonneg hg.le (sq_nonneg s),mul_neg_of_pos_of_neg hs.2 (hv.trans h₂)]
  obtain ⟨x,hx,he'⟩:=intermediate_value_Ioo hv.le hh.continuousOn ⟨hr,hu⟩
  obtain ⟨y,hy,hf⟩:=intermediate_value_Ioo' h₁.le hh.continuousOn ⟨ht,hu⟩
  exact ⟨x,y,z,hx.2.trans hy.1,hy.2,hz,he',hf,he⟩
private theorem null {u v w b c d:ℝ} (h₁:u<v) (h₂:v<w)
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

theorem coeff (h:Shore v):∃a:Sheet,a.Side ∧ a.v< -(decode v).A ∧ a.q=(decode v).q ∧
    a.B=B (decode v) ∧ a.C=C (decode v) ∧ a.Δ=d (decode v):=by
  let p:=decode v
  obtain ⟨x,y,z,hx,hy,hz,he,hf,hg⟩:=poles h
  have hy':y<0:=hy.trans (neg_neg_of_pos h.high.mode.1)
  let a:Sheet:=((p.q,x),(y,z))
  have diff (t:ℝ) (hh:H p t=0) (hl:(t-x)*(t-y)*(t-z)=0):
      (1-t)*((B p-a.B)*t+(C p-a.C))-(d p-a.Δ)*t=0:=by
    unfold H at hh
    simp only [a,Sheet.B,Sheet.C,Sheet.Δ,Sheet.q,Sheet.u,Sheet.v,Sheet.w]
    linear_combination p.q*hl - hh
  have hj:=null hx (hy'.trans hz.1) (diff x he (by simp)) (diff y hf (by simp)) (diff z hg (by simp))
  simp only [sub_eq_zero] at hj
  exact ⟨a,⟨⟨h.high.mode.2.2,hx,hy'.trans hz.1,(top h.high.mode).trans_eq hj.2.1,
    (signs h.high h.weak).1.trans_eq hj.2.2⟩,hy',hz⟩,hy,rfl,hj.1.symm,hj.2.1.symm,hj.2.2.symm⟩
theorem sheet (h:Shore v):∃a:Sheet,a.Side ∧ Sheet.Bow.A a+a.v<0 ∧ a.data=decode v:=by
  let p:=decode v
  have hp:p.indefinite:=h.high.mode
  obtain ⟨a,ha,hy,hq,hb,hc,hd⟩:=coeff h
  have hz:a.P=P p:=by unfold Sheet.P P;rw [hq]
  have ht:Sheet.Bow.A a=p.A:=by rw [Sheet.Bow.A,hb,hz,B,mul_div_cancel_left₀ _ (high hp).ne']
  refine ⟨a,ha,by rw [ht];linarith only [hy],?_⟩
  unfold Sheet.data;rw [hq,hb,hc,hd,hz]
  have he:(-1-d p+B p-2*C p)/(B p*P p)=p.e:=by
    unfold d;field_simp [(base hp).ne',(high hp).ne'];ring
  change Params.mk p.q (C p / (B p)^2) (B p/P p) _ _ =p
  rw [he,←j hp h.weak,C,mul_div_cancel_left₀ _ (pow_ne_zero _ (base hp).ne'),B,mul_div_cancel_left₀ _ (high hp).ne']
end Form
end Chambers.Sct.Jump.Shoal.Wake
