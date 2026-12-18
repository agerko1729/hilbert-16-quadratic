import WallEnergy261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold.Wall.Params
variable (p:Params)
def width:=3*p.i-p.N
theorem width_eq:p.width=2*p.i-p.v-p.b:=by unfold width N;ring
structure Rim (p:Params) : Prop extends Seed p where
  gap: |p.v| ≤ p.b
  order: |p.k| ≤ |p.v|
  other: 0<p.j
  trace: 0<p.k*p.width
  sign: p.num≤0
variable {p}
theorem Track.rim (h:Track p):Rim p:=
  ⟨h.toCore.toSeed,h.width.le,h.order,h.other,by rw [width_eq];exact h.trace,h.sign⟩
namespace Rim
variable (h:Rim p)
include h
theorem signs:0<p.k ∧ p.k≤p.v ∧ p.b+p.v<2*p.i ∨ p.k<0 ∧ p.v≤p.k ∧ 2*p.i<p.b+p.v:=by
  have he:=h.order
  have ht:=h.trace
  rw [width_eq] at ht
  rcases mul_pos_iff.mp h.side with ⟨hk,hv⟩|⟨hk,hv⟩
  · rw [abs_of_pos hk,abs_of_pos hv] at he
    exact .inl ⟨hk,he,by linarith only [pos_of_mul_pos_right ht hk.le]⟩
  rw [abs_of_neg hk,abs_of_neg hv] at he
  exact .inr ⟨hk,by linarith only [he],by linarith only [neg_of_mul_pos_right ht hk.le]⟩
theorem plus:0<p.b+p.k:=by
  rcases h.signs with ⟨hk,_,_⟩|⟨hk,hv,hb⟩
  · exact add_pos h.pos hk
  unfold i at hb;linarith only [hk,hv,hb]
theorem high:1<p.N:=by
  unfold N i
  rcases h.signs with ⟨hk,hv,_⟩|⟨hk,hv,hb⟩
  · linarith only [hv,h.pos]
  unfold i at hb;linarith only [hk,hb]
theorem rail (hh:0<p.b-p.v):Track p:=by
  have hw: |p.v| < p.b :=by
    rw [abs_lt]
    refine ⟨?_,sub_pos.mp hh⟩
    rcases h.signs with ⟨hk,hv,_⟩|⟨hk,hv,hb⟩
    · linarith only [hk,hv,h.pos]
    linarith only [hb,h.center]
  exact ⟨⟨h.toSeed,hw,h.other⟩,h.order,by rw [←width_eq];exact h.trace,h.sign⟩
theorem under:0<p.k*p.S:=by
  rcases h.signs with ⟨hk,hv,hb⟩|⟨hk,hv,hb⟩
  · unfold i at hb
    have he:0≤(p.v-p.k)*(2-p.b-p.v):=mul_nonneg (sub_nonneg.mpr hv) (by linarith only [hb,hk])
    have hh:0<p.k*(1+p.k+p.b-p.v):=mul_pos hk (by linarith only [hk,h.gap,le_abs_self p.v])
    apply mul_pos hk
    unfold S;linarith only [he,hh]
  have he:0<p.N-3:=by unfold N i;unfold i at hb;linarith only [hb,hk]
  have hw: (p.N-3)*(p.k-p.v)-3*p.k*p.v<0:=by
    apply neg_of_mul_neg_right _ h.pos.le
    have ht:=h.sign
    change (p.N/3-1)*(p.k*p.v+p.b*(p.k-p.v))-p.k*p.v*p.b≤0 at ht
    nlinarith only [ht,mul_pos he h.side]
  have hh:p.k*(p.b+1+2*p.k+p.v)<0:=mul_neg_of_neg_of_pos hk (by unfold i at hb;linarith only [hb])
  apply mul_pos_of_neg_of_neg hk
  unfold S N i at *;linarith only [hw,hh]
theorem drift:0<p.k*p.A:=by
  rw [A,←mul_div_assoc,show p.k*(2*p.b*p.S)=2*p.b*(p.k*p.S) by ring]
  exact div_pos (mul_pos (mul_pos (by norm_num) h.pos) h.under) h.plus
theorem force:0<p.k*p.di:=by
  have hw:0≤p.k*(p.v-p.k):=by
    rcases h.signs with ⟨hk,hv,_⟩|⟨hk,hv,_⟩
    · exact mul_nonneg hk.le (sub_nonneg.mpr hv)
    exact mul_nonneg_of_nonpos_of_nonpos hk.le (sub_nonpos.mpr hv)
  rw [di,c,show p.k*(p.i*(6*p.b*(p.v-p.k)+p.A))=p.i*(6*p.b*(p.k*(p.v-p.k))+p.k*p.A) by ring]
  exact mul_pos h.center (add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (by norm_num) h.pos.le) hw) h.drift)
end Rim
end Chambers.Sct.Hold.Wall.Params