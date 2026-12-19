import SkiesHavenUnbroken261
import AscendBasinCrack261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven
open Chambers.Affine Trine
open Offset (Raw)
open FourCycles (Params)
open Ascend.Basin (side well well_val)
open Fence.Two (quartic value)
variable {p:Params} {x y:ℝ}
structure Quay (p:Params):Prop where
  A:0<p.A
  q:0<p.q
  k:p.q<1
  C:p.C<0
  pole:p.α=0
  back:0<p.β
  opens:side p false
namespace Quay
variable (h:Quay p)
include h
theorem range:p.saddleRange:=p.saddleRange_of_positive h.A h.q h.k
theorem flat:p.R p.A=0:=neg_eq_zero.mp ((div_eq_zero_iff.mp h.pole).resolve_right (add_pos zero_lt_one h.A).ne')
theorem near0:0<quartic p 0:=by
  have ha:=h.A
  have ht:=h.q
  have hv:0<p.t:=by unfold Params.t;positivity
  simp only [quartic,zero_pow (by decide:2≠0),zero_pow (by decide:3≠0),zero_pow (by decide:4≠0),mul_zero,add_zero,sub_zero];positivity
theorem near1:0<quartic p (-1):=by
  have he:0<p.R (-1):=(div_pos_iff_of_pos_right (add_pos zero_lt_one h.A)).mp h.back
  rw [Fence.Two.value (by norm_num)];positivity
theorem between:∃x∈Ioo (-1:ℝ) 0,quartic p x<0:=by
  obtain ⟨z,hz,he⟩:=h.opens
  have hf:well p z=quartic p (-z):=by
    unfold well quartic FourCycles.Confinement.c₁ FourCycles.Confinement.c₂;ring
  rw [hf] at he
  have hh: -z∈Icc (-1:ℝ) 0:=⟨neg_le_neg hz.2,neg_nonpos.mpr hz.1⟩
  exact ⟨-z,⟨hh.1.lt_of_ne (fun e=>h.near1.not_gt (e.symm ▸ he)),hh.2.lt_of_ne (fun e=>h.near0.not_gt (e ▸ he))⟩,he⟩
theorem far:∃x,x< -1∧quartic p x<0:=by
  let P:=fun z:ℝ=>p.q*(p.A*p.t)^2*z^4+(1-p.A)*(p.A*p.t)*z^3+(p.j-p.A*p.t)*z^2-p.e*z+p.C
  have ht:Continuous P:=by unfold P;fun_prop
  have hs:P 0<0:=by simpa [P] using h.C
  have hv:∀ᶠz in 𝓝[>] (0:ℝ),z∈Ioo 0 1:=Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨z,hz,hp⟩:=(hv.and ((ht.continuousAt.eventually_lt_const hs).filter_mono nhdsWithin_le_nhds)).exists
  have hh:quartic p (-1/z)*z^4=P z:=by unfold P quartic;field_simp [hz.1.ne'];ring
  exact ⟨-1/z,(div_lt_iff₀ hz.1).mpr (by linarith only [hz.2]),neg_of_mul_neg_left (hh.trans_lt hp) (pow_pos hz.1 _).le⟩
omit h in
theorem zero (hl:x<y) (hr:quartic p x*quartic p y<0):∃u∈Ioo x y,quartic p u=0:=by
  have hc:Continuous (quartic p):=by unfold quartic;fun_prop
  obtain ⟨u,hu,he⟩:=(mul_neg_iff.mp hr).elim
    (fun e=>intermediate_value_Icc' hl.le hc.continuousOn ⟨e.2.le,e.1.le⟩)
    (fun e=>intermediate_value_Icc hl.le hc.continuousOn ⟨e.1.le,e.2.le⟩)
  exact ⟨u,⟨hu.1.lt_of_ne (fun e=>left_ne_zero_of_mul hr.ne (e.symm ▸ he)),hu.2.lt_of_ne (fun e=>right_ne_zero_of_mul hr.ne (e ▸ he))⟩,he⟩
theorem supply:∃r:Coast.Row p,r.d=p.A∧ -1<r.b:=by
  obtain ⟨x,hx,hh⟩:=h.far
  obtain ⟨y,hy,he⟩:=h.between
  obtain ⟨a,ha,hr⟩:=zero hx (mul_neg_of_neg_of_pos hh h.near1)
  obtain ⟨b,hb,hs⟩:=zero hy.1 (mul_neg_of_pos_of_neg h.near1 he)
  obtain ⟨c,hc,ht⟩:=zero hy.2 (mul_neg_of_neg_of_pos he h.near0)
  have hv (u:ℝ) (hu:u<0) (hk:quartic p u=0):p.R u=0:=by
    rw [value hu.ne] at hk;exact (mul_eq_zero.mp hk).resolve_left (pow_ne_zero _ hu.ne)
  exact ⟨⟨a,b,c,p.A,ha.2,ha.2.trans hb.1,hb.2.trans hc.1,hy.1.trans hc.1,hc.2,h.A,
    hv _ (ha.2.trans neg_one_lt_zero) hr,hv _ (hb.2.trans hy.2) hs,hv _ hc.2 ht,h.flat⟩,rfl,hb.1⟩
end Quay
end Chambers.Skies.Median.Haven