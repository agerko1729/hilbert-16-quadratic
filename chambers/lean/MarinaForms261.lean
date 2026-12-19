import MarinaCanopy261
import MarinaStop261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Marina
open Chambers.Affine
variable {f g:Coeff} {m:Plane} {q B C s t x:ℝ} {L:Matrix2}
open FourCycles Ascend Confinement
open Ascend.Basin.Shove (coeff tilted tippedGap)
variable {y k l r u:ℝ}
open Tests (chart)
theorem screenp {p:DoubleParams} (hp:p.SmallRegion) (hm:0<m.2):Canopy (pos p) m:=by
  have hb:0<1+2*p.q:=by linarith only [hp.hq]
  have ha: (chart (pos p)).score=p.L*(1+2*p.q)^2:=by
    unfold DoubleParams.L
    change (1-p.q)*(1+2*p.q)^2*p.C+p.q*(1+p.q)*(-1)^2=_
    have ht:1+p.q*2≠0:=by linarith only [hb]
    field_simp
  exact ⟨hp.hq,hp.hQ,ha.symm ▸ (mul_pos hp.hL (sq_pos_of_pos hb)),
    div_pos (zero_lt_one.trans hp.hp.1) hb,(by change (-1:ℝ)≠0;norm_num),hm,fun h=>(by change (0:ℝ)< -1 at h;linarith)⟩
theorem screenn {p:Params} (hp:LeastSide p) (hm:0<m.2) (ht:0<p.field.trace m):Canopy (neg p) m:=by
  have hb:0<1+2*p.q:=by linarith only [hp.left]
  have hg:0<1-p.q:=by linarith only [hp.right]
  have ha: (chart (neg p)).score=p.θ*((1-p.q)*(1+2*p.q)^2):=by
    unfold Params.θ Params.k
    change (1-p.q)*(1+2*p.q)^2*p.C+p.q*(1+p.q)*1^2=_
    have ht:1+p.q*2≠0:=by linarith only [hb]
    field_simp
  exact ⟨hp.left,hp.right,ha.symm ▸ (mul_pos hp.theta (mul_pos hg (sq_pos_of_pos hb))),div_pos hp.pos hb,
    one_ne_zero,hm,fun _=>by rwa [mn,←field_trace,model_field]⟩

theorem cautionp {p:DoubleParams} (hp:p.SmallRegion) (hm:0<m.2) (ht:tr (pos p).make m≠0)
    (hg:m∈(field (pos p).make).good) (hr:Tests.Robust (pos p).make m):
    Tests.Clean (field (pos p).make) m:=by
  apply strict_canopy (screenp hp hm) hg ht _ hr
  rw [mp,field_eq] at hg ⊢
  exact bendp hp hm hg.1
theorem cautionn {p:Params} (hp:LeastSide p) (hm:0<m.2) (ht:0<tr (neg p).make m)
    (hg:m∈(field (neg p).make).good) (hr:Tests.Robust (neg p).make m):
    Tests.Clean (field (neg p).make) m:=by
  have hv:0<p.field.trace m:=by rwa [mn,←field_trace,model_field] at ht
  apply strict_canopy (screenn hp hm hv) hg ht.ne' _ hr
  rw [mn,model_field] at hg ⊢
  exact bendn hp hm hv hg
def Sharp (q B C:ℝ):Prop:=-(1/2)<q ∧ q<0 ∧ 0<(1-q)*(1+2*q)^2*C+q*(1+q)*B^2 ∧ B≠0
theorem Sharp.pos (h:Sharp q B C):0<C:=by
  have hb:0<1-q:=by linarith [h.2.1]
  have hc:0<1+q:=by linarith [h.1]
  have hv:0<(1-q)*(1+2*q)^2*C:=by
    linarith only [h.2.2.1,mul_nonpos_of_nonpos_of_nonneg (mul_neg_of_neg_of_pos h.2.1 hc).le (sq_nonneg B)]
  exact pos_of_mul_pos_right hv (by positivity)
def Claim (f:Coeff) (m:Plane):Prop:=m∈(field f).good ∧ tr f m≠0 ∧ neutral f ∧ Tests.Robust f m
theorem Claim.move {A:Matrix2} {u:Plane} {d:ℝ} (h:Claim f m) (hd:d≠0) (he:Pushes A u (d • f) g):
    Claim g (act A m+u):=by
  have ht:tr g (act A m+u)=d*tr f m:=by rw [(he.eigenvalues m).1];simp [tr];ring
  have hv:det g (act A m+u)=d^2*det f m:=by rw [(he.eigenvalues m).2];simp [det];ring
  have h₀:vel f m=0:=(field_eval ..).symm.trans h.1.1
  have hg:=h.1.2
  rw [field_trace,field_det] at hg
  refine ⟨⟨?_,?_⟩,ht.symm ▸ mul_ne_zero hd h.2.1,he.orbital.carry_neutral (Bautin.neutral_scale hd h.2.2.1),
    (h.2.2.2.scale hd).push he⟩
  · rw [field_eval,he.forward,vel,smul_hom,←vel,h₀,smul_zero,act_zero]
  rw [field_trace,field_det,ht,hv]
  nlinarith only [mul_lt_mul_of_pos_left hg (sq_pos_of_ne_zero hd)]

end Chambers.Rock.Marina
