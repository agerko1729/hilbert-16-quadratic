import SurgeFocal261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
open Reef (mark)
open Reef.Base (run pack)
namespace Area
variable (h:Area q C r)
include h
theorem exactRoot (hb:b r=0) (hg:gap q C r=0):Hopf.first (F q C r) (root q r)=0:=by
  rw [h.turnRoot hb,hg,mul_zero,zero_div]
theorem maps:Reef.Base.j (atRoot q C r)=1/(1-K r):=by
  unfold Reef.Base.j
  rw [h.eqB,show Reef.Base.a (atRoot q C r)=q from rfl]
  rw [show 1+2*q+ -K r*(1+2*q)=(1+2*q)*(1-K r) by ring]
  rw [div_mul_eq_div_div,div_self h.T.ne']
theorem position:q<Reef.Base.j (atRoot q C r) ∧ Reef.Base.j (atRoot q C r)<0:=by
  have hs:=sub_neg.mpr h.zone
  rw [h.maps]
  exact ⟨(lt_div_iff_of_neg hs).mpr (by linarith only [h.large]),div_neg_of_pos_of_neg one_pos hs⟩
theorem downRoot (hb:b r=0) (hg:gap q C r=0):Hopf.second (F q C r) (root q r)<0:=by
  let v:=atRoot q C r
  have hp:=h.fit (h.seat.mpr hb) h.k
  obtain ⟨ha,hc⟩:=hp.focal (h.flat hb) (h.good hb)
  have hv:Reef.Base.Clean v:=by
    refine ⟨h.lo,h.hi,h.bright hb,?_,h.eqTr hb,ha.symm.trans (h.exactRoot hb hg)⟩
    have hk:=hp.score
    exact hk.symm ▸ mul_pos h.hard (sq_pos_of_pos (div_pos hp.y hp.x))
  have hd:Reef.V (pack v).1=Reef.Base.j v:=sub_eq_self.mpr hv.silent
  obtain ⟨hs,ht⟩:=h.position
  have ht':Reef.V (pack v).1<0:=hd.trans_lt ht
  have hs':Reef.Q (pack v).1<Reef.V (pack v).1:=hs.trans_eq hd.symm
  have hw:=pos_of_mul_pos_right hv.side (sub_nonneg.mpr hs'.le)
  change Hopf.second (F q C r) (root q r)=Hopf.second (run v) mark at hc
  rw [hc,hv.law]
  have h₁:0<Reef.T (pack v).1:=h.T
  have h₂:=hv.large
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h₁
    (by linarith only [ht',h₁])) hw) (by have ha:=sq_pos_of_neg ht';positivity)
end Area
end Chambers.Rock.Surge