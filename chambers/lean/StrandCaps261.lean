import StrandBirth261

/-! The maximum of an upper orbit is
    strictly below the saddle. Any two
    lower turns on it coincide. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Wire
open FourCycles
open ChamberTimeIntegral (Column)
open ChamberEndpointVariation (Family move)

open Strand (Fan)
variable {v:Site} {c:Knot v}
variable {G:Set Plane} {x m:Plane}
theorem travels (hp:(decode v).field.PeriodicOrbit G) (hx:x∈G) (t:ℝ):
    Strand.March.go (F v) x t∈G:=by
  obtain ⟨z,T,hz,hh⟩:=Lift.of_periodic (f:=F v) hp
  obtain ⟨s,hs⟩:=hh.symm ▸ (mem_image_of_mem Lift.up hx)
  have he:Strand.March.drive (F v) x 0=z (0+s):=by rw [zero_add,hs,Strand.March.start]
  have ht:=(Strand.March.solution (F v) x).unique (hz.toTrajectory.solution.shift s) he
  obtain ⟨y,hy,he⟩:=hh ▸ mem_range_self (t+s)
  rw [Strand.March.go,ht,show (fun t=>z (t+s)) t=Lift.up y from he.symm,Lift.affine_up];exact hy

structure Cap (v:Site) (G:Set Plane) (x:Plane):Prop where
  mem:x∈G
  height:(decode v).A<x.2
  force:(decode v).R x.2<0
  center:x=point v x.2
  bound:∀ z∈G,z.2≤x.2
  bottom:∀ a b:ℝ,0<a → a<(decode v).A → 0<b → b<(decode v).A →
    point v a∈G → point v b∈G → a=b

private theorem extremes {p:Params} {L:Loop p.field} (d:Saddle.TwoArcs p L) {w:Plane}
    (hw:w∈range L.z) (he:(p.field.eval w).2=0):w=L.z d.a ∨ w=L.z d.b:=by
  obtain ⟨t,rfl⟩:=hw
  obtain ⟨u,hu,h⟩:=d.periodic.exists_mem_Ioc (sub_pos.mpr (d.ab.trans d.bc)) t d.a
  have hu:u∈Ioc d.a d.c:=by simpa using hu
  rw [h] at he ⊢
  rcases hu.2.eq_or_lt with ht|ht
  · exact .inl (ht ▸ d.closed)
  rcases lt_trichotomy u d.b with hh|hh|hh
  · exact ((d.rising _ ⟨hu.1,hh⟩).ne' he).elim
  · exact .inr (congrArg L.z hh)
  exact ((d.falling _ ⟨hh,ht⟩).ne he).elim

theorem cap (hp:(decode v).indefinite) (hg:(decode v).field.PeriodicOrbit G)
    (ha:∃ x∈G,0<x.2):∃ x,Cap v G x:=by
  obtain ⟨z,ho,hz,⟨T,hT,he⟩,rfl⟩:=hg
  let L:Loop (decode v).field:=⟨z,ho,hz,T,hT,he⟩
  obtain ⟨_,⟨s,rfl⟩,hs⟩:=ha
  obtain ⟨d⟩:=Saddle.arcs_of_positive ((decode v).saddleRange_of_positive hp.1 hp.2.2.1 hp.2.2.2) L ⟨s,hs⟩
  have ht {a:ℝ} (ha:0<a):((decode v).field.eval (point v a)).2=0:=by rw [point,Params.field_nullcline _ ha.ne']
  refine ⟨L.z d.b,mem_range_self _,d.straddle.2,d.top,?_,?_,?_⟩
  · exact ChamberHomoclinic.agree (p:=decode v) (x:=L.z d.b) (y:=point v (L.z d.b).2)
      (d.pos _).ne' rfl (d.turn_b.trans (ht (d.pos _)).symm)
  · have hc:IsCompact (range z):=he.compact_of_continuous hT.ne'
      (continuous_iff_continuousAt.mpr fun t=>(ho t).continuousAt)
    obtain ⟨u,⟨s,rfl⟩,hm⟩:=hc.exists_isMaxOn (range_nonempty z) continuous_snd.continuousOn
    have hi:IsLocalMax (fun t=>(z t).2) s:=.of_forall fun t=>hm (mem_range_self t)
    have hv:((decode v).field.eval (z s)).2=0:=hi.hasDerivAt_eq_zero (ho s).snd
    have hb: (z s).2≤(L.z d.b).2:=by
      rcases extremes d (w:=z s) (mem_range_self s) hv with h|h
      · rw [h];exact (d.straddle.1.trans d.straddle.2).le
      rw [h]
    exact fun w hw=>(hm hw).trans hb
  have hj {a:ℝ} (ha:0<a) (hl:a<(decode v).A) (hh:point v a∈range z):a=(L.z d.a).2:=by
    rcases extremes d hh (ht ha) with he|he
    · have hh:=congrArg Prod.snd he;exact hh
    have hv:=congrArg Prod.snd he
    exact ((hl.trans d.straddle.2).ne hv).elim
  exact fun _ _ ha hl hb hh he hv=>(hj ha hl he).trans (hj hb hh hv).symm

theorem Cap.below (h:Cap v G x) (hw:Well (decode v)) (hm:Crest v m):x.2<m.2:=by
  by_contra! he
  rcases he.eq_or_lt with he|he
  · exact h.force.ne (he ▸ hm.root hw)
  exact h.force.not_gt (hm.further hw he)
end Chambers.Sct.Jump.Wire