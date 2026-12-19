import SkiesHollySpan261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Holly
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
open Larch (Bank Proper Sap Grove)

variable {m:Plane} {I J L R:ℝ}
open FourCycles FourCycles.One.Stable
open FourCycles.Confinement (disk_return horiz)
open Vale (Core Under)

variable {b:ℝ}

open Sycamore (Twin Plot Banked Pass)
variable {g:ℝ→Params} {t s:ℝ} {n:ℝ→Plane}

variable {a r u:ℝ}

open Fence.Two (quartic value)
namespace Span
variable (h:Span p)
include h
theorem near0:0<quartic p 0:=by
  have ha:=h.pos
  have ht:=h.q
  have hv:0<p.t:=by unfold Params.t;positivity
  simp only [quartic,zero_pow (by decide:2≠0),zero_pow (by decide:3≠0),zero_pow (by decide:4≠0),mul_zero,add_zero,sub_zero];positivity
theorem near1:0<quartic p (-1):=by
  have he:0<p.R (-1):=(div_pos_iff_of_pos_right (add_pos zero_lt_one h.pos)).mp h.back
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

theorem up:∃d∈Ioc 0 p.A,p.R d=0:=by
  have hc:Continuous (quartic p):=by unfold quartic;fun_prop
  have hs:quartic p p.A≤0:=by rw [value h.pos.ne'];exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h.R_A
  obtain ⟨d,hd,he⟩:=intermediate_value_Icc' h.pos.le hc.continuousOn ⟨hs,h.near0.le⟩
  have hv:=hd.1.lt_of_ne (fun e=>h.near0.ne' (e.symm ▸ he))
  rw [value hv.ne'] at he
  exact ⟨d,⟨hv,hd.2⟩,(mul_eq_zero.mp he).resolve_left (sq_pos_of_pos hv).ne'⟩
theorem supply:∃r:Coast.Row p,r.d≤p.A∧ -1<r.b:=by
  obtain ⟨x,hx,hh⟩:=h.far
  obtain ⟨y,hy,he⟩:=h.between
  obtain ⟨a,ha,hr⟩:=Quay.zero hx (mul_neg_of_neg_of_pos hh h.near1)
  obtain ⟨b,hb,hs⟩:=Quay.zero hy.1 (mul_neg_of_pos_of_neg h.near1 he)
  obtain ⟨c,hc,ht⟩:=Quay.zero hy.2 (mul_neg_of_neg_of_pos he h.near0)
  have hv (u:ℝ) (hu:u<0) (hk:quartic p u=0):p.R u=0:=by
    rw [value hu.ne] at hk;exact (mul_eq_zero.mp hk).resolve_left (pow_ne_zero _ hu.ne)
  obtain ⟨d,hd,hD⟩:=h.up
  exact ⟨⟨a,b,c,d,ha.2,ha.2.trans hb.1,hb.2.trans hc.1,hy.1.trans hc.1,hc.2,hd.1,
    hv _ (ha.2.trans neg_one_lt_zero) hr,hv _ (hb.2.trans hy.2) hs,hv _ hc.2 ht,hD⟩,hd.2,hb.1⟩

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
  simp only [mul_eq_zero,sub_eq_zero,h.C.ne,false_or,or_assoc] at hh
  rw [hm]
  rcases hh with hh|hh|hh|hh <;> simp [hh]
theorem simple:SimpleZeros (model p):=by
  obtain ⟨r,_,_⟩:=h.supply
  obtain ⟨h₁,h₂,h₃⟩:=signs r h.C
  intro z hz
  rw [←field_det,model_field]
  rcases h.four r ((evalu ..).trans hz) with rfl|rfl|rfl|rfl
  · exact h₁.ne'
  · have hk:=(derivative (r.bc.trans r.right).ne r.rb).unique (four_D r r.b)
    rw [sub_self,add_zero,mul_zero,zero_mul,add_zero] at hk
    intro hn
    rw [hn,mul_zero] at hk
    exact (mul_ne_zero h.C.ne (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr r.bc.ne)
      (sub_ne_zero.mpr ((r.bc.trans r.right).trans r.top).ne)) (sub_ne_zero.mpr r.ab.ne'))) hk.symm
  · exact h₂.ne'
  exact h₃.ne'

theorem upper (r:Coast.Row p) (hm:0<m.2) (hz:p.field.eval m=0):m=root p r.d:=by
  rcases h.four r hz with rfl|rfl|rfl|he
  · exact ((r.low.trans neg_one_lt_zero).not_ge hm.le).elim
  · exact ((r.bc.trans r.right).not_ge hm.le).elim
  · exact (r.right.not_ge hm.le).elim
  exact he
theorem bay (hz:p.field.eval m=0) (hm:0<m.2):Dune.Bay p m:=by
  obtain ⟨r,_,_⟩:=h.supply
  have hr:=h.upper r hm hz
  exact ⟨h.sun,hm,hz,hr.symm ▸ (signs r h.C).2.2,fun a ha hb=>(h.upper r ha hb).trans hr.symm⟩
theorem finite:(Limit.fixed (model p)).Finite:=Limit.simple_finite_fixed h.simple h.sun.infinity
end Span
end Chambers.Skies.Median.Haven.Holly