import SkiesLarchBorder261
import AscendDuneArchWind261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Larch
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

open Birch (cap shadow)
theorem shadow_pos (h:Rest p) (hb:p.θ≤p.β) (hx:x∈Ioo (0:ℝ) 1) (hu:well p x≤0):
    0<X p:=by
  have ha:=h.pos
  have hk:=h.k_pos
  have hq:=h.left
  have he:0<Birch.cap p x:=by
    have hg:=mul_nonpos_of_nonneg_of_nonpos hk.le hu
    rw [Birch.shadow h hx.1.ne'] at hg
    have hf:=nonpos_of_mul_nonpos_right hg (add_pos ha hx.1)
    have hh:0<p.β-(1-x)*p.θ:=by linarith only [mul_pos hx.1 h.away,mul_nonneg (sub_nonneg.mpr hx.2.le) (sub_nonneg.mpr hb)]
    apply pos_of_mul_pos_right _ (mul_nonneg (sub_nonneg.mpr hx.2.le) (sq_nonneg p.t))
    linarith only [mul_pos (mul_pos hk hh) (sq_pos_of_pos hx.1),hf]
  have hl:0<(1+p.q)*x-p.q:=by
    unfold Birch.cap at he
    apply pos_of_mul_pos_right _ (mul_pos hk ha).le
    linarith only [he,mul_pos (mul_pos (add_pos zero_lt_one hq) hx.1) (add_pos hk (mul_pos hq hx.1))]
  apply pos_of_mul_pos_left _ hl.le
  unfold X Birch.cap Params.k at *
  linarith only [he,mul_nonneg (mul_pos hq (add_pos zero_lt_one hq)).le (sq_nonneg (1-x))]
theorem width (h:Rest p) (hb:p.θ≤p.β) (ho:side p false):0<X p:=by
  have hq:Quay p:=⟨h.pos,h.left,h.right,h.down,h.pole,h.away,ho⟩
  obtain ⟨x,hx,he⟩:=hq.between
  apply shadow_pos h hb (x:= -x) ⟨neg_pos.mpr hx.2,by linarith only [hx.1]⟩
  rw [show well p (-x)=Fence.Two.quartic p x by unfold well Fence.Two.quartic FourCycles.Confinement.c₁ FourCycles.Confinement.c₂;ring]
  exact he.le

structure Bank (p:Params):Prop extends Rest p where
  broad:0<X p
namespace Bank
variable (h:Bank p)
include h
theorem tpos:0<p.t:=inv_pos.mpr h.bank
theorem lift:1+p.q<p.A*p.k:=by have he:=h.broad;unfold X at he;linarith only [he]
theorem tall:1<p.A:=by
  have hv:=h.lift
  unfold Params.k at hv
  linarith only [hv,h.left,mul_pos h.left h.pos]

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
theorem bay (ho:side p false):Dune.Bay p (vertex p):=by
  obtain ⟨r,hd,_⟩:=(h.quay ho).supply
  refine ⟨h.toRest.toSun,h.pos,h.toRest.zero,h.positive,fun m hm he=>?_⟩
  rcases h.four r he with rfl|rfl|rfl|rfl
  · exact ((r.ab.trans (r.bc.trans r.right)).not_gt hm).elim
  · exact ((r.bc.trans r.right).not_gt hm).elim
  · exact (r.right.not_gt hm).elim
  rw [hd,apex p h.pos]

theorem height (he:p.θ<0) (hg:0≤grade p):p.k<p.q*p.A:=by
  rw [h.grade,score] at hg
  apply sub_pos.mp;apply pos_of_mul_pos_left _ h.away.le
  linarith only [hg, mul_neg_of_pos_of_neg (mul_pos h.k_pos (sq_pos_of_pos (add_pos zero_lt_one h.pos))) he]
theorem strong (he:p.θ<0) (hg:0≤grade p):5<Focused.strength p:=by
  have hk:=h.height he hg
  have hv:=h.lift
  unfold Params.k at hk hv
  unfold Focused.strength
  linarith only [hk,hv]
end Bank
end Chambers.Skies.Median.Haven.Larch