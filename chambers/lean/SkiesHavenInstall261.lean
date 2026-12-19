import SkiesHavenTriad261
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
structure Installed (w:Data):Prop where
  go:v.fit p
  quay:Quay p
  high:0<v.L p
  left:v.left<0
  h:w.Roots
  eq:w.f=v.rf p
  edge:w.q=v.edge p p.A
variable {p}
theorem install (hf:v.fit p) (h:Quay p) (hl:0<v.L p) (hu:v.left<0):∃w,v.Installed p w:=by
  obtain ⟨r,he,_⟩:=h.supply
  have hT:=v.triad hf h hl hu r he
  obtain ⟨b,hb,hA,_,hq,_,hF⟩:=FourRoots.extract (v.form hl) hT.angle hT.k hT.first hT.second hT.third hT.order hT.neg hT.pos
  rw [v.key_one] at hA
  let w:=Data.castRow b (v.rf p 4)
  have hw:w.Roots:=Data.cast_roots _ _ hb
  have hr:w.row 1=b:=by rw [←hA];exact Data.cast_id _ _
  refine ⟨w,hf,h,hl,hu,hw,?_,?_⟩
  · unfold Data.f;rw [←hA];exact (Data.cast_field b _ hb.angle).trans hF
  change (w.row 1).q=_
  rwa [hr]
namespace Installed
variable {v} {w:Data} (h:v.Installed p w)
include h
theorem weak:Weak w:=by unfold Weak;rw [h.eq,h.edge,v.edge_trace h.go h.quay h.high]
theorem k:w.k=v.K:=by rw [←h.h.k_id,h.eq];rfl
theorem shear:w.m=v.left*v.L p:=by rw [←h.h.shear,h.eq];rfl
theorem m:w.m<0:=h.shear.trans_lt (mul_neg_of_neg_of_pos h.left h.high)
theorem area':area w=v.z p*v.j p:=by
  have he:=area_eq h.h
  rw [h.eq] at he
  change -v.j p*v.z p= -area w at he
  linarith only [he]
theorem order (r:Coast.Row p) (hd:r.d=p.A):w.p=v.edge p r.c ∧ w.r=v.edge p r.a ∧ w.s=v.edge p r.b:=by
  have he:=v.triad h.go h.quay h.high h.left r hd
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
end Installed
end Deck
end Chambers.Skies.Median.Haven