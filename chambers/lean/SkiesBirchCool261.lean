import SkiesBirchWidth261
import AscendDunePoles261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Birch
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)

structure Cool (p:Params):Prop extends Rest p where
  angle:0<p.θ
  broad:0<X p
  low:p.q<1/3
namespace Cool
variable (h:Cool p)
include h
theorem index:Index p:=⟨by linarith only [h.left],h.low,h.left.ne',h.down.ne,h.angle⟩
theorem bud:Vale.Bud p:=⟨h.index,h.pos,h.pole,h.positive⟩
theorem lift:1+p.q<p.A*p.k:=by have he:=h.broad;unfold X at he;linarith only [he]
theorem tall:1<p.A:=by
  have hv:=h.lift
  unfold Params.k at hv
  linarith only [hv,h.left,mul_pos h.left h.pos]
theorem small:FourCycles.Definite.Small p:=⟨h.pos,h.left,h.k_pos,h.down,h.angle⟩
theorem quay (ho:side p false):Quay p:=⟨h.pos,h.left,h.right,h.down,h.pole,h.away,ho⟩
theorem upper_zero {m:Plane} (he:p.field.eval m=0): m.2≠0 ∧ m=root p m.2 ∧ p.R m.2=0:=by
  have hv:=congrArg Prod.snd he
  rw [p.field_eval] at hv
  change m.1*m.2+p.A/(1+2*p.q)=0 at hv
  have hk:0<p.A/(1+2*p.q):=div_pos h.pos h.bank
  have hz:m.2≠0:=by intro hh;rw [hh,mul_zero,zero_add] at hv;exact hk.ne' hv
  have hf:m=root p m.2:=by
    refine Prod.ext ?_ rfl
    change m.1=p.xNull m.2
    rw [p.xNull_eq,eq_div_iff hz]
    unfold Params.t;rw [div_eq_mul_inv] at hv;linarith only [hv]
  rw [hf,root,p.field_nullcline hz] at he
  exact ⟨hz,hf,congrArg Prod.fst he⟩
theorem four (r:Coast.Row p) {m:Plane} (he:p.field.eval m=0):
    m=root p r.a∨m=root p r.b∨m=root p r.c∨m=root p r.d:=by
  obtain ⟨hx,hm,hz⟩:=h.upper_zero he
  have hh:=r.quad m.2
  rw [Fence.Two.value hx,hz,mul_zero] at hh
  have hh:=hh.symm
  simp only [mul_eq_zero,sub_eq_zero,h.down.ne,false_or,or_assoc] at hh
  rw [hm]
  rcases hh with hh|hh|hh|hh <;> simp [hh]
theorem simple (ho:side p false):SimpleZeros (model p):=by
  obtain ⟨r,_,_⟩:=(h.quay ho).supply
  obtain ⟨h₁,h₂,h₃⟩:=signs r h.down
  intro z hz
  rw [←field_det,model_field]
  rcases h.four r ((evalu ..).trans hz) with rfl|rfl|rfl|rfl
  · exact h₁.ne'
  · have hk:=(derivative (r.bc.trans r.right).ne r.rb).unique (four_D r r.b)
    rw [sub_self,add_zero,mul_zero,zero_mul,add_zero] at hk
    intro hn
    rw [hn,mul_zero] at hk
    exact (mul_ne_zero h.down.ne (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr r.bc.ne)
      (sub_ne_zero.mpr ((r.bc.trans r.right).trans r.top).ne)) (sub_ne_zero.mpr r.ab.ne'))) hk.symm
  · exact h₂.ne'
  exact h₃.ne'
theorem finite (ho:side p false):(Limit.fixed (model p)).Finite:=
  Limit.affine_finite_fixed (Zeros.finite (leading_of_good_infinity h.toRest.toSun.infinity) (h.simple ho)) h.toRest.toSun.infinity
theorem dale (ho:side p false):Dale p (vertex p):=by
  obtain ⟨r,hd,_⟩:=(h.quay ho).supply
  refine ⟨h.angle,h.pos,h.toRest.zero,h.positive,fun m hm he=>?_⟩
  rcases h.four r he with rfl|rfl|rfl|rfl
  · exact ((r.ab.trans (r.bc.trans r.right)).not_gt hm).elim
  · exact ((r.bc.trans r.right).not_gt hm).elim
  · exact (r.right.not_gt hm).elim
  rw [hd,apex p h.pos]
end Cool
end Chambers.Skies.Median.Haven.Birch