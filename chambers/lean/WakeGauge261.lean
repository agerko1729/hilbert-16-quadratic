import WakeForm261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Wake
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {w:Site→Plane} {x y z:ℝ} {c:Knot v}

open Inlet (Sheet)
variable {a:Sheet} {p:Params}

namespace Gauge
open Inlet.Sheet.Bow (A)
theorem mode (h:a.Side):a.data.indefinite:=
  ⟨Sheet.Bow.pos h,div_pos h.good.2.2.2.1 (sq_pos_of_pos h.bp),h.good.1⟩
theorem root (h:a.Side):a.data.α=0:=by
  have hb:=h.bp
  have hp:=h.good.leading
  have hh:a.data.R a.data.A=0:=by
    rw [Params.R_at_A _ (mode h).1.ne' hp.ne']
    simp only [Sheet.data,Params.t,show 1+2*a.q=a.P from rfl]
    field_simp;ring
  rw [Params.α,hh,neg_zero,zero_div]
def scale (a:Sheet):=a.Δ/((1-a.q)*(a.P+a.B)^2*a.B)
theorem value (h:a.Side):0<scale a:=div_pos h.good.pos
  (mul_pos (mul_pos (sub_pos.mpr h.good.1.2) (sq_pos_of_pos (add_pos h.good.leading h.bp))) h.bp)
theorem force (h:a.Side):a.data.θ-a.data.β*a.data.f a.data.p=scale a*a.sign:=by
  have hb:=h.bp
  have hp:=h.good.leading
  have ha:=h.good.pos
  have hk:=sub_pos.mpr h.good.1.2
  have ht:=a.beta hp hb
  have hr:a.data.β=(1+a.data.A)*a.data.C+(1+a.Δ-a.B-(a.data.A-1)*(1+a.q)*a.data.A)/(a.B*a.P):=by
    rw [←ht,mul_div_cancel_left₀ _ (mul_pos hb hp).ne'];ring
  rw [hr,Sheet.sign,show a.V=(a.q+a.B+a.C-1)/a.Δ by rw [h.good.sum_val,mul_div_cancel_left₀ _ ha.ne']]
  simp only [Sheet.Z,scale,Params.θ,Params.k,Params.f,Params.p,Sheet.data,show 1+2*a.q=a.P from rfl]
  field_simp
  unfold Sheet.P;ring
theorem positive (h:a.Side) (hb:0<a.data.β):0<Fade.score a.data ↔ 0<a.sign:=by
  rw [Fade.score,sub_pos,lt_div_iff₀ hb,mul_comm,←sub_pos,force h]
  exact mul_pos_iff_of_pos_left (value h)
theorem narrow (h:a.Side) (hs:a.sign≤0):a.q<1/4 ∧ 1+2*a.q < (1-2*a.q)*A a:=by
  have hp:=h.good.leading
  have hq:=h.good.1.1
  have ha:=Sheet.Bow.pos h
  have hb:=Sheet.Bow.equal h
  have hz:a.P*(1+A a)=a.Z:=by unfold Sheet.Z;linarith only [hb]
  have he:(1+A a)*(a.V+a.q)≤1:=by
    apply le_of_mul_le_mul_left _ hp
    rw [←mul_assoc,hz,mul_one]
    exact sub_nonpos.mp hs
  have hx:=sub_pos.mpr (h.un.trans one_pos)
  have hy:=sub_pos.mpr (h.split.1.trans one_pos)
  have hw:=sub_pos.mpr h.split.2.2
  have hh:0<2-a.u-a.v:=by linarith only [hx,hy]
  have hi:4/(2-a.u-a.v)≤1/(1-a.u)+1/(1-a.v):=by
    field_simp
    nlinarith only [sq_nonneg (a.u-a.v)]
  have hj:4/(2-a.u-a.v)<a.V:=by
    have hr:1<1/(1-a.w):=(lt_div_iff₀ hw).mpr (by linarith only [h.split.2.1])
    unfold Sheet.V;linarith only [hi,hr]
  have hu:0<a.V:=(div_pos (by norm_num) hh).trans hj
  have hv:(1+A a)*a.q<1:=by linarith only [he,mul_pos (add_pos one_pos ha) hu]
  have hl:2+4*A a< -a.u-a.v:=by
    have hk:4/(2-a.u-a.v)<1/(1+A a):=by
      apply hj.trans
      apply (lt_div_iff₀ (add_pos one_pos ha)).mpr
      linarith only [he,mul_pos (add_pos one_pos ha) hq]
    linarith only [(div_lt_div_iff₀ hh (add_pos one_pos ha)).mp hk]
  have hA:1+2*a.q < (1-2*a.q)*A a:=by
    unfold Sheet.B Sheet.P at hb;linarith only [hb,mul_pos hq hw,mul_lt_mul_of_pos_left hl hq]
  have hk:0<1-2*a.q:=pos_of_mul_pos_left (hp.trans hA) ha.le
  exact ⟨by linarith only [mul_lt_mul_of_pos_left hA hq,mul_lt_mul_of_pos_left hv hk],hA⟩
end Gauge
end Chambers.Sct.Jump.Shoal.Wake
