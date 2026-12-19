import SkiesHollyOrder261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Deck
open Chambers.Affine Trine
open Offset (Raw)
open FourCycles (Params)
open Chart Wheel
open Holly (Span)
variable (v:Deck) {p:Params} {x y:ℝ}

theorem vane_marks (hf:v.fit p) (h:Span p) (hl:0<v.L p) (hu:v.left<0) (r:Coast.Row p) (he:r.d≤p.A) (hfoc:tr (v.rf p) (v.edge p r.d)^2≤4*det (v.rf p) (v.edge p r.d)):
    Skies.Three (v.rf p) (v.edge p r.c) (v.edge p r.d) (v.edge p r.a):=by
  have hh:=v.form hl
  have hi: (v.rf p) 6≠0:=(v.key_one p).trans_ne one_ne_zero
  obtain ⟨ha,hc,hd⟩:=signs r h.C
  have hz:=r.low.trans neg_one_lt_zero
  have h₁:=v.marks hf h.pos hl hz.ne r.ra ha
  have h₂:=v.marks hf h.pos hl r.right.ne r.rc hc
  have h₃:=v.marks hf h.pos hl r.top.ne' r.rd hd
  have hv:0<(v.map p (v.edge p r.d)).2:=by
    rw [edge,v.direct_map hl.ne'];exact mul_pos v.hs r.top
  have hA:=v.vane_neg hl _ h₃.1 hfoc hv
  have ho:=v.vane_high hf h hu ⟨r.left,r.right⟩ r.top he
  have hn:v.X p r.a≠v.X p r.d:=by
    intro he
    have hg: v.edge p r.a=v.edge p r.d:=by
      rw [(hh.1.point h₁.1 hi).2,(hh.1.point h₃.1 hi).2]
      exact congrArg _ he
    exact (hz.trans r.top).ne (v.rigid hl hg)
  have he:v.X p r.d<v.X p r.a:=by
    rcases hn.lt_or_gt with hp|hp
    · exact (hA.not_gt (FourRoots.spread hh hi h₂ h₁ h₃ (v.vane_dec h (r.ab.trans r.bc) r.right) hp).2).elim
    exact hp
  have he:0<v.X p r.a:=(FourRoots.spread hh hi h₂ h₃ h₁ ho he).2
  have hj:0<v.j p:=by unfold j z;linarith only [mul_lt_mul_of_pos_right v.narrow hl]
  exact ⟨v.k,mul_neg_of_neg_of_pos (neg_neg_of_pos hj) (mul_pos v.tilt hl),hi,h₂,h₃,h₁,ho,hA,he⟩

structure Vane (p:Params) (m:Plane) (w:Data) where
  go:v.fit p
  span:Span p
  high:0<v.L p
  prior:v.left<0
  h:w.Roots
  row:Coast.Row p
  top:row.d≤p.A
  focus:tr (v.rf p) (v.edge p row.d)^2≤4*det (v.rf p) (v.edge p row.d)
  mark:m=root p row.d
  eq:w.f=v.rf p
  edge:w.q=v.edge p row.d
theorem vane (hf:v.fit p) (h:Span p) (hl:0<v.L p) (hu:v.left<0) {m:Plane}
    (hz:p.field.eval m=0) (hy:0<m.2) (ht:p.field.trace m^2≤4*p.field.det m):
    ∃w,Nonempty (v.Vane p m w):=by
  obtain ⟨r,he,_⟩:=h.supply
  have hm:=h.upper r hy hz
  have hx:tr (v.rf p) (v.edge p r.d)^2≤4*det (v.rf p) (v.edge p r.d):=by
    rw [edge,←hm,(v.eigen hf h.pos hl.ne' m).1,(v.eigen hf h.pos hl.ne' m).2,mul_pow,←mul_assoc]
    exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)
  have hT:=v.vane_marks hf h hl hu r he hx
  obtain ⟨b,hb,hA,_,hq,_,hF⟩:=FourRoots.extract (v.form hl) hT.angle hT.k hT.first hT.second hT.third hT.order hT.neg hT.pos
  rw [v.key_one] at hA
  let w:=Data.castRow b (v.rf p 4)
  have hw:w.Roots:=Data.cast_roots _ _ hb
  have hr:w.row 1=b:=by rw [←hA];exact Data.cast_id _ _
  refine ⟨w,hf,h,hl,hu,hw,r,he,hx,hm,?_,?_⟩
  · unfold Data.f;rw [←hA];exact (Data.cast_field b _ hb.angle).trans hF
  change (w.row 1).q=_
  rwa [hr]

namespace Vane
variable {v} {m:Plane} {w:Data} (h:v.Vane p m w)
include h
theorem k:w.k=v.K:=by rw [←h.h.k_id,h.eq];rfl
theorem shear:w.m=v.left*v.L p:=by rw [←h.h.shear,h.eq];rfl
theorem area':area w=v.z p*v.j p:=by
  have he:=area_eq h.h
  rw [h.eq] at he
  change -v.j p*v.z p= -area w at he
  linarith only [he]
theorem order:w.p=v.edge p h.row.c ∧ w.r=v.edge p h.row.a ∧ w.s=v.edge p h.row.b:=by
  have he:=v.vane_marks h.go h.span h.high h.prior h.row h.top h.focus
  rw [←h.eq,←h.edge] at he
  have hp : w.p=v.edge p h.row.c:=by
    rcases h.h.marks he.first.1 he.first.2.le with hg|hg|hg
    · exact hg.symm
    · exact (he.order.ne (congrArg Prod.fst hg)).elim
    exact ((he.order.trans he.neg).not_gt ((congrArg Prod.fst hg).symm ▸ h.h.v)).elim
  have hx:w.r=v.edge p h.row.a:=by
    rcases h.h.marks he.third.1 he.third.2.le with hg|hg|hg
    · rw [hp] at hg;exact (he.pos.not_gt ((congrArg Prod.fst hg).symm ▸ he.order.trans he.neg)).elim
    · exact (he.pos.not_gt ((congrArg Prod.fst hg).symm ▸ he.neg)).elim
    exact hg.symm
  refine ⟨hp,hx,?_⟩
  have hz:vel w.f (v.edge p h.row.b)=0:=h.eq.symm ▸ v.zero_rise h.go h.span.pos h.high.ne' (equilibrium (h.row.bc.trans h.row.right).ne h.row.rb)
  rcases h.h.one.all ((h.h.fixed _).mp hz) with hg|hg|hg|hg
  · exact (h.row.bc.ne (v.rigid h.high (hg.trans hp))).elim
  · exact ((h.row.bc.trans (h.row.right.trans h.row.top)).ne (v.rigid h.high (hg.trans h.edge))).elim
  · exact (h.row.ab.ne' (v.rigid h.high (hg.trans hx))).elim
  exact hg.symm
end Vane
end Chambers.Skies.Median.Haven.Deck