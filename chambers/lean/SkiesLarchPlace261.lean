import SkiesBirchSource261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven
open Chambers.Affine Trine
open Offset (Raw)
open FourCycles (Params)
namespace Deck
variable (v:Deck) (p:Params)
open Chart Wheel
def Ahead:=∀ r:Coast.Row p,r.d=p.A→v.X p r.c<v.X p p.A
variable {p}
theorem three_marks (hf:v.fit p) (h:Quay p) (hl:0<v.L p) (hu:v.Ahead p) (r:Coast.Row p) (he:r.d=p.A):
    Skies.Three (v.rf p) (v.edge p r.c) (v.edge p p.A) (v.edge p r.a):=by
  have hh:=v.form hl
  have hi: (v.rf p) 6≠0:=(v.key_one p).trans_ne one_ne_zero
  obtain ⟨ha,hc,hd⟩:=signs r h.C
  rw [he] at hd
  have hz:=r.low.trans neg_one_lt_zero
  have h₁:=v.marks hf h.A hl hz.ne r.ra ha
  have h₂:=v.marks hf h.A hl r.right.ne r.rc hc
  have h₃:=v.marks hf h.A hl h.A.ne' h.flat hd
  have hv:0<(v.map p (v.edge p p.A)).2:=by
    rw [edge,v.direct_map hl.ne'];exact mul_pos v.hs h.A
  have hA:=v.first_neg hl _ h₃.1 (v.edge_trace hf h hl) h₃.2 hv
  have ho:=hu r he
  have hn:v.X p r.a≠v.X p p.A:=by
    intro he
    have hg: v.edge p r.a=v.edge p p.A:=by
      rw [(hh.1.point h₁.1 hi).2,(hh.1.point h₃.1 hi).2]
      exact congrArg _ he
    exact (hz.trans h.A).ne (v.rigid hl hg)
  have he:v.X p p.A<v.X p r.a:=by
    rcases hn.lt_or_gt with hp|hp
    · exact (hA.not_gt (FourRoots.spread hh hi h₂ h₁ h₃ (v.dec_X h (r.ab.trans r.bc) r.right) hp).2).elim
    exact hp
  have he:0<v.X p r.a:=(FourRoots.spread hh hi h₂ h₃ h₁ ho he).2
  have hj:0<v.j p:=by unfold j z;linarith only [mul_lt_mul_of_pos_right v.narrow hl]
  exact ⟨v.k,mul_neg_of_neg_of_pos (neg_neg_of_pos hj) (mul_pos v.tilt hl),hi,h₂,h₃,h₁,ho,hA,he⟩
variable (p)
structure Placed (w:Data):Prop where
  go:v.fit p
  quay:Quay p
  high:0<v.L p
  prior:v.Ahead p
  h:w.Roots
  eq:w.f=v.rf p
  edge:w.q=v.edge p p.A
variable {p}
theorem place (hf:v.fit p) (h:Quay p) (hl:0<v.L p) (hu:v.Ahead p):∃w,v.Placed p w:=by
  obtain ⟨r,he,_⟩:=h.supply
  have hT:=v.three_marks hf h hl hu r he
  obtain ⟨b,hb,hA,_,hq,_,hF⟩:=FourRoots.extract (v.form hl) hT.angle hT.k hT.first hT.second hT.third hT.order hT.neg hT.pos
  rw [v.key_one] at hA
  let w:=Data.castRow b (v.rf p 4)
  have hw:w.Roots:=Data.cast_roots _ _ hb
  have hr:w.row 1=b:=by rw [←hA];exact Data.cast_id _ _
  refine ⟨w,hf,h,hl,hu,hw,?_,?_⟩
  · unfold Data.f;rw [←hA];exact (Data.cast_field b _ hb.angle).trans hF
  change (w.row 1).q=_
  rwa [hr]
namespace Placed
variable {v} {w:Data} (h:v.Placed p w)
include h
theorem weak:Weak w:=by unfold Weak;rw [h.eq,h.edge,v.edge_trace h.go h.quay h.high]
theorem k:w.k=v.K:=by rw [←h.h.k_id,h.eq];rfl
theorem shear:w.m=v.left*v.L p:=by rw [←h.h.shear,h.eq];rfl
theorem pin_eq:v.pin p=(w.f,w.q):=by rw [pin,h.eq,h.edge,Deck.edge,apex p h.quay.A]
theorem area':area w=v.z p*v.j p:=by
  have he:=area_eq h.h
  rw [h.eq] at he
  change -v.j p*v.z p= -area w at he
  linarith only [he]
theorem order (r:Coast.Row p) (hd:r.d=p.A):w.p=v.edge p r.c ∧ w.r=v.edge p r.a ∧ w.s=v.edge p r.b:=by
  have he:=v.three_marks h.go h.quay h.high h.prior r hd
  rw [←h.eq,←h.edge] at he
  have hp : w.p=v.edge p r.c:=by
    rcases h.h.marks he.first.1 he.first.2.le with hg|hg|hg
    · exact hg.symm
    · exact (he.order.ne (congrArg Prod.fst hg)).elim
    exact ((he.order.trans he.neg).not_gt ((congrArg Prod.fst hg).symm ▸ h.h.v)).elim
  have hx:w.r=v.edge p r.a:=by
    rcases h.h.marks he.third.1 he.third.2.le with hg|hg|hg
    · rw [hp] at hg;exact (he.pos.not_gt ((congrArg Prod.fst hg).symm ▸ he.order.trans he.neg)).elim
    · exact (he.pos.not_gt ((congrArg Prod.fst hg).symm ▸ he.neg)).elim
    exact hg.symm
  refine ⟨hp,hx,?_⟩
  have hz:vel w.f (v.edge p r.b)=0:=h.eq.symm ▸ v.zero_rise h.go h.quay.A h.high.ne' (equilibrium (r.bc.trans r.right).ne r.rb)
  rcases h.h.one.all ((h.h.fixed _).mp hz) with hg|hg|hg|hg
  · exact (r.bc.ne (v.rigid h.high (hg.trans hp))).elim
  · exact ((r.bc.trans (r.right.trans h.quay.A)).ne (v.rigid h.high (hg.trans h.edge))).elim
  · exact (r.ab.ne' (v.rigid h.high (hg.trans hx))).elim
  exact hg.symm
end Placed
end Deck
end Chambers.Skies.Median.Haven