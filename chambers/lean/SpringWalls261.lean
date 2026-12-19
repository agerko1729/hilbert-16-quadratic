import SpringFrame261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Spring
open Offset (Raw)
open FourCycles Confinement One.Stable Ascend
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
open Surge.Fold (Book point)
open Surge.Fold.Book (W V)
open Ascend.Basin.Shove (Key)
variable {f:Coeff} {p:Raw} {m:Plane} {G:Set Plane} {x y s t M N:ℝ} {v:Key}
open Chambers.Affine
namespace Slope
variable {r:ℝ} {z:Plane}
variable (h:Dock f p M N m) (hr:Ray p r)
theorem stripe_cont (p:Raw) (r:ℝ):Continuous (stripe p r):=by unfold stripe;fun_prop
include hr in
theorem lining (hx:0≤stripe p r x) (hy:0≤stripe p r y) (ha:t∈Icc x y):0≤stripe p r t:=by
  by_contra! hv
  have H:0<y-x:=by
    apply sub_pos.mpr (lt_of_le_of_ne (ha.1.trans ha.2) ?_)
    intro he
    have hd:t=x:=le_antisymm (ha.2.trans_eq he.symm) ha.1
    rw [hd] at hv;exact hv.not_ge hx
  have hu:(y-x)*stripe p r t=(y-t)*stripe p r x+(t-x)*stripe p r y+(y-x)*beta p r*r*(y-t)*(t-x):=by
    unfold stripe;ring
  have h₁:=sub_nonneg.mpr ha.1
  have h₂:=sub_nonneg.mpr ha.2
  have hr' := hr.1
  have hb := hr.2.2
  exact (mul_neg_of_pos_of_neg H hv).not_ge (hu.symm ▸ (by positivity))
include h hr in
theorem walls:∃l u,0<l ∧ l<M ∧ M<u ∧ stripe p r l=0 ∧ stripe p r u=0:=by
  have hm:0<stripe p r M:=by
    rw [stripe_eq h.family.law.pos,←source_base h]
    exact mul_pos h.family.law.pos (depth h hr)
  have hb:=hr.2.2
  have hv:=h.family.leading.2.2
  have hl:stripe p r 0<0:=by simpa [stripe] using mul_neg_of_pos_of_neg hb (neg_neg_of_pos hv)
  let a:=beta p r*r
  have ha:0<a:=mul_pos hb hr.1
  let u:=M+1+|D p r|/a
  have hu:M<u:=by unfold u;linarith only [div_nonneg (abs_nonneg (D p r)) ha.le]
  have hx:0<a*u+D p r:=by
    rw [show a*u=a*(M+1)+|D p r| by unfold u;rw [mul_add,mul_div_cancel₀ _ ha.ne']]
    linarith only [mul_pos ha (add_pos h.family.law.pos one_pos),neg_le_abs (D p r)]
  have hd:stripe p r u<0:=by
    rw [show stripe p r u= -(beta p r*p.g+u*(a*u+D p r)) by unfold stripe a;ring]
    exact neg_neg_of_pos (add_pos (mul_pos hb hv) (mul_pos (h.family.law.pos.trans hu) hx))
  obtain ⟨l,hl',hh⟩:=intermediate_value_Icc h.family.law.pos.le (stripe_cont p r).continuousOn ⟨hl.le,hm.le⟩
  obtain ⟨v,hv',hk⟩:=intermediate_value_Icc' hu.le (stripe_cont p r).continuousOn ⟨hd.le,hm.le⟩
  exact ⟨l,v,hl'.1.lt_of_ne (fun he=>hl.ne (he.symm ▸ hh)),hl'.2.lt_of_ne (fun he=>hm.ne' (he ▸ hh)),
    hv'.1.lt_of_ne (fun he=>hm.ne' (he.symm ▸ hk)),hh,hk⟩
include h in
theorem mark_slope:∀ᶠy in 𝓝 M,(y<M→0<well p y) ∧ (M<y→well p y<0):=by
  have hv:=h.family.root h.zero
  rw [h.seat] at hv
  have hd:deriv (well p) M<0:=by
    rw [(slope h.family.law.pos.ne').deriv,←show m=(eqX p M,M) from source_base h]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos h.pos) h.family.law.pos
  filter_upwards [eventually_nhdsWithin_sign_eq_of_deriv_neg hd hv.2.2] with y ha
  exact ⟨fun hb=>sign_eq_one_iff.mp (ha.trans (sign_pos (sub_pos.mpr hb))),
    fun hb=>sign_eq_neg_one_iff.mp (ha.trans (sign_neg (sub_neg.mpr hb)))⟩
end Slope
end Chambers.Rock.Spring