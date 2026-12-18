import SkiesEastern261

/-! The side of the nonextreme secant at an eastern
mixed circuit, including its equatorial vertices. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Trine.Data
open Chambers.Affine Wheel Skies Chart FourRoots
variable (w : Data)
def arcSplit (q : Space) := q.1.1+(w.B+w.C)*q.2-w.B*w.C*q.1.2
def arcBridge (q : Space) := q.1.1+(w.A-w.v)*q.2+w.A*w.v*q.1.2
def arcQ (q : Space) := q.1.1*q.1.2+q.2^2
theorem cArcSplit : Continuous w.arcSplit := by unfold arcSplit;fun_prop
theorem arc_flow (q : Space) : arcQ q=w.arcSplit q*q.1.2+(q.2-w.B*q.1.2)*(q.2-w.C*q.1.2) := by
  unfold arcQ arcSplit;ring

namespace Roots
variable {w} (h : w.Roots) {N : Network w.f} {q : Space} {K : Set Plane}
include h
theorem high_move (q : Space) :
    hom w.f q.1 q.2=(w.k*w.arcBridge q*w.arcSplit q+w.excess*arcQ q,arcQ q) := by
  unfold f F;rw [h.one.rectangle]
  ext <;> simp [hom,rect,row,arcBridge,arcSplit,excess,phase,tilt₀,arcQ,Row.data,
    Duet.Hyper.Data.c,Duet.Hyper.Data.e,Duet.Hyper.Data.j,Duet.Hyper.Data.d] <;> ring

theorem derivSplit {z : ℝ→Space} {t : ℝ} (hz : HasDerivAt z (compact w.f (z t)) t)
    (he : w.arcSplit (z t)=0) : deriv (w.arcSplit ∘ z) t=w.phase*arcQ (z t) := by
  have ha : HasDerivAt (fun u=>(z u).1.1) (compact w.f (z t)).1.1 t := hz.fst.fst
  have hb : HasDerivAt (fun u=>(z u).1.2) (compact w.f (z t)).1.2 t := hz.fst.snd
  have hc : HasDerivAt (fun u=>(z u).2) (compact w.f (z t)).2 t := hz.snd
  have hh : HasDerivAt (w.arcSplit ∘ z) (w.arcSplit (compact w.f (z t))) t :=
    (ha.add (hc.const_mul _)).sub (hb.const_mul _)
  rw [hh.deriv,compact,h.high_move,he]
  unfold arcSplit excess at *
  dsimp
  linear_combination -(radial w.f (z t))*he

theorem east_net (hN : N.Pivot w.r) (hq : q∈N.support) : q.1.2<0 ∧ 0<w.arcSplit q := by
  have hs : Ribbon w.f w.r N.support := .inr ⟨_,hN,rfl⟩
  have hy (q : Space) (hq : q∈N.support) := h.rot₂ hs hq
  refine ⟨hy _ hq,?_⟩
  have hh : Ribbon.Sided N.support w.arcSplit := by
    apply hs.cut (fun _ _=>w.cArcSplit.continuousAt)
    intro z t hq hz he
    rw [h.derivSplit hz he,w.arc_flow,he,zero_mul,zero_add]
    have hp := (N.disk_mem hq).2
    exact mul_pos (h.lower_phase hs) (mul_pos
      (sub_pos.mpr ((mul_neg_of_pos_of_neg h.posB (hy _ hq)).trans_le hp))
      (sub_pos.mpr ((mul_neg_of_pos_of_neg h.hC (hy _ hq)).trans_le hp)))
  rcases hh with hh|hh
  · exact hh q hq
  exfalso
  apply hN.uncut (-w.B*w.C,-1)
  right
  intro p hp
  have he : Network.line w.r (-w.B*w.C,-1) p=w.arcSplit p-p.2*w.splitLine w.r := by
    simp [Network.line,arcSplit,splitLine,wedge];ring
  rw [he]
  exact sub_neg.mpr ((hh p hp).trans_le (mul_nonneg (N.disk_mem hp).2 h.splitR.le))

theorem west_disk {x : Plane} (hc : Binest.Circle w.f w.p K) (hx : x∈Binest.Disk w.p K) :
    0<x.2 ∧ x.2<1/w.B ∧ w.splitLine x<0 := by
  obtain ⟨v,hv,t,ht,rfl⟩ := hx
  obtain ⟨hp,_,hh⟩ := h.west_need hc.orbit hc.around
  have hs (x : Plane) (hx : x∈K) : 0<x.2 ∧ x.2<1/w.B := by
    have hy := hh _ hx
    have hz := inv_pos.mp (h.posB.trans hy)
    refine ⟨hz,(lt_div_iff₀ h.posB).mpr ?_⟩
    rw [←one_div,lt_div_iff₀ hz,mul_comm] at hy;exact hy
  have hL := (h.gap_side hc hp (fun _ hx=>(hs _ hx).2) hv).2 h.splitP
  have hr : w.p.2=1/w.A := congrArg Prod.snd w.pole
  rw [second_mix,split_mix,hr]
  refine ⟨Drift.Good.mix (one_div_pos.mpr h.posA) (hs _ hv).1 ht,?_,?_⟩
  · linarith only [Drift.Good.mix (sub_pos.mpr (one_div_lt_one_div_of_lt h.posB h.hA))
      (sub_pos.mpr (hs _ hv).2) ht]
  linarith only [Drift.Good.mix (neg_pos.mpr h.splitP) (neg_pos.mpr hL) ht]

end Roots
end Chambers.Trine.Data