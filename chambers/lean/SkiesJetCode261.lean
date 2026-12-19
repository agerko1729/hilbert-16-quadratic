import SkiesJetEdge261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Jet.Patch
open Chambers.Affine Wheel Trine
variable {p C s:ℝ} {x y:Patch} {e:Bool} {w:Data}
theorem model_roots (hc:0<C) (hp:0<p) (ha:x.2.1<x.1) (hb:1<x.2.1) (hv:0<x.2.2):
    (model p x C).Roots:=by
  refine ⟨?_,?_,?_,hc,mul_pos hc hv⟩
  · change 1<p+1;linarith only [hp]
  · exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right ha 1) hc) C
  exact lt_add_of_pos_right C (mul_pos hc (sub_pos.mpr hb))
theorem Base.root (hx:Base p x) (hc:0<C):(model p x C).Roots:=model_roots hc hx.power hx.outer hx.gap hx.side
theorem model_H (hr:(model p x C).Roots):Median.H (model p x C)=C*(h p x-1):=by
  have he:=H_val hr
  change (2*(p+1)+1)*Median.H (model p x C)=(p+1)*(_+_-_)-2*C at he
  rw [show a (model p x C)=C*(x.1-1) from cut_a ..,show b (model p x C)=C*(x.2.1-1) from cut_b ..,
    show u (model p x C)=C+C*x.2.2 from rfl] at he
  have hp:1<p+1:=hr.k
  have hu:2*p+3≠0:=by linarith only [hp]
  have : 0<p:=by linarith only [hp]
  unfold h;field_simp;linarith only [he]
theorem Base.identity (hx:Base p x):model p x C=hx.table.model C:=rfl
theorem Base.mark_eq (hx:Base p x) (hc:0<C):
    mark p x=x.2.1⁻¹*C*(x.2.1-1)*J (model p x C):=by
  unfold mark z J model;rw [cut_b]
  change _=x.2.1⁻¹*C*(x.2.1-1)*(1/(C*(x.2.1-1))-(p+1-1)/C-1/(C+C*x.2.2))
  have hb:=hx.gap;have hv:=hx.side
  field_simp [ne_of_gt (sub_pos.mpr hb)];ring
theorem Base.of_mark (hx:Base p x) (hc:0<C) (hm:0≤mark p x):Sheet (model p x C):=by
  have he:=hx.root hc
  rw [hx.mark_eq hc] at hm
  have hb:=hx.gap
  have hh:0≤J (model p x C):=nonneg_of_mul_nonneg_right hm (by positivity)
  refine ⟨he,cut_weak he,(gapJ he).mpr ?_⟩
  unfold J at hh;linarith only [hh,one_div_pos.mpr (posU he)]
def point (w:Data):Patch:=(w.A/w.C,w.B/w.C,w.v/w.C)
theorem model_point (h:Sheet w):model (w.k-1) (point w) w.C=w:=by
  rw [model,sub_add_cancel,point]
  dsimp only
  have he (x:ℝ):w.C*(x/w.C-1)=x-w.C:=by field_simp [h.h.hC.ne']
  rw [he,he,mul_div_cancel₀ _ h.h.hC.ne']
  exact weak_id h.h h.ht
theorem basis (h:Sheet w) (he:lip w≤a w):Base (w.k-1) (point w):=by
  have ht:=nonneg_of_mul_nonneg_right ((lip_id h.h).symm ▸ mul_nonneg h.h.posK.le (sub_nonneg.mpr he)) (rise_pos h.h)
  have hm:Median.H w=w.C*(Patch.h (w.k-1) (point w)-1):=by
    have hi:=model_H (p:=w.k-1) (x:=point w) (C:=w.C) (by rw [model_point h];exact h.h)
    rwa [model_point h] at hi
  refine ⟨sub_pos.mpr h.h.k,(one_lt_div h.h.hC).mpr h.h.hB,div_lt_div_of_pos_right h.h.hA h.h.hC,div_pos h.h.v h.h.hC,?_⟩
  apply (div_le_iff₀ h.h.hC).mpr
  unfold b at ht;linarith only [ht,hm]

theorem margin (hr:(model p x C).Roots): (p+1)*(a (model p x C)-lip (model p x C))=
    rise (model p x C)*C*(h p x-x.2.1):=by
  change (model p x C).k*_=_
  rw [←lip_id hr,model_H hr,show b (model p x C)=C*(x.2.1-1) from cut_b ..];ring
theorem state (h:Sheet w) (hl:lip w<a w) (hj:0<J w) (he:ell w<0):Terrain (w.k-1) (point w):=by
  have hb:=basis h hl.le
  let P:=hb.table
  have hi:P.model w.C=w:=model_point h
  have hm:=margin (hb.root h.h.hC)
  rw [model_point h,sub_add_cancel] at hm
  have ht:=pos_of_mul_pos_right ((mul_pos h.h.posK (sub_pos.mpr hl)).trans_eq hm)
    (mul_pos (rise_pos h.h) h.h.hC).le
  refine ⟨hb,(P.opened h.h.hC).mpr (hi.symm ▸ hj),sub_pos.mp ht,?_⟩
  rw [coeff h.h] at he
  have hv:=neg_of_mul_neg_right he (mul_pos h.h.hC (span_pos h.h)).le
  change P.L<0
  rwa [←P.idL hb.aligned h.h.hC,hi]
end Chambers.Skies.Median.Jet.Patch