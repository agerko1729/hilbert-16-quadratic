import JettyLightBirth261
import QuayExpand261
import StrandCaps261

/-! The nullcline lies strictly between the two saddle branches.
    A periodic orbit crossing it close to the saddle forces
    a positive displacement of the bottom endpoints. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Wire.Flex
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
variable {p:Params}
variable {G:Set Plane} {x:Plane}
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

theorem cap (hp:(decode v).saddleRange) (hg:(decode v).field.PeriodicOrbit G)
    (ha:∃ x∈G,0<x.2):∃ x,Cap v G x:=by
  obtain ⟨z,ho,hz,⟨T,hT,he⟩,rfl⟩:=hg
  let L:Loop (decode v).field:=⟨z,ho,hz,T,hT,he⟩
  obtain ⟨_,⟨s,rfl⟩,hs⟩:=ha
  obtain ⟨d⟩:=Saddle.arcs_of_positive hp L ⟨s,hs⟩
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

open ChamberTimeIntegral (Column)
open ChamberEndpointVariation (Family move)

open Strand (Fan)
variable {v:Site} {c:Knot v}
namespace Scene
variable {p:Panel v c} {b:Scene v p} {w:Site} {G:Set Plane} {x:Plane}

theorem inside (h:b.Band w) (hw:0<(decode w).A) (hr:p.Rails w) (hx:Cap w G x)
    (hl:b.l<x.2) (hy:x.2<(p.S.a w).2):x∈b.V w:=by
  have hh:b.B.Band b.κ b.N (p.spot w) x.2:=
    ⟨h.pos,hy,h.eq,h.center,fun y hi=>h.all _ ⟨hl.le.trans hi.1,hi.2⟩⟩
  obtain ⟨_,⟨l⟩,⟨r⟩⟩:=hr
  obtain ⟨s,hs,he⟩:=r.base hh (r.small.trans hx.height)
  obtain ⟨t,ht,hf⟩:=l.apex hh (l.small.trans hx.height)
  have h₁:=r.down _ hs
  have h₂:=l.down _ ht
  rw [he,scaled,one_smul] at h₁
  rw [hf,scaled,neg_one_smul] at h₂
  have hp:0<x.2:=hw.trans hx.height
  have hv: ((decode w).field.eval x).2=0:=by rw [hx.center,point,Params.field_nullcline _ hp.ne']
  rw [Params.field_eval] at h₁ h₂ hv
  simp only [Fan.base,Fan.apex,add_zero,sub_zero,Prod.snd_neg] at h₁ h₂
  dsimp only at hv
  refine ⟨⟨hl,hy⟩,?_,?_⟩ <;> apply (mul_lt_mul_iff_left₀ hp).mp
  · exact lt_of_add_lt_add_right (h₁.trans_eq hv.symm)
  exact lt_of_add_lt_add_right (hv.trans_lt (neg_neg_iff_pos.mp h₂))

namespace Signal
variable (s:b.Signal)
theorem small:∀ᶠ z in 𝓝 ((v,0):LaunchSite),
    s.y z∈Ioo 0 (decode z.1).A ∧ s.z z∈Ioo 0 (decode z.1).A:=by
  obtain ⟨⟨l⟩,⟨r⟩⟩:=b.anchors.self_of_nhds
  rw [one_smul,p.rpoint] at l
  rw [neg_one_smul,p.lpoint] at r
  have hi:=s.fits.self_of_nhds
  have he:s.y (v,0)=p.bottom:=congrArg Prod.snd (hi.1.some.unique l)
  have hf:s.z (v,0)=p.bottom:=congrArg Prod.snd (hi.2.some.unique r)
  have hp:0<p.bottom:=sub_pos.mpr c.positive
  have hh:p.bottom<(decode v).A:=sub_lt_self _ c.bottom
  have ha:ContinuousAt (fun z:LaunchSite=>(decode z.1).A) (v,0):=continuousAt_fst.snd.fst
  have hy:=s.Yreg.continuousAt
  have hz:=s.Zreg.continuousAt
  exact ((hy.eventually_const_lt (hp.trans_eq he.symm)).and (hy.eventually_lt ha (he.trans_lt hh))).and
    ((hz.eventually_const_lt (hp.trans_eq hf.symm)).and (hz.eventually_lt ha (hf.trans_lt hh)))

include s in
theorem detects:∀ᶠ z:Site×Plane in 𝓝 (v,p.S.a v),∀ G,0<(decode z.1).A →
    (decode z.1).field.PeriodicOrbit G → Cap z.1 G z.2 → z.2.2<(p.S.a z.1).2 → 0<p.gap z.1:=by
  obtain ⟨L,M,R,hL,_,hR,h⟩:=s.bounds
  obtain ⟨P,hP,T,hT,hh⟩:=mem_nhds_prod_iff.mp s.small
  obtain ⟨l,r,hr,he⟩:=mem_nhds_iff_exists_Ioo_subset.mp hT
  have hc:ContinuousAt (Prod.fst:Site×Plane→Site) (v,p.S.a v):=continuousAt_fst
  have hz:ContinuousAt (fun z:Site×Plane=>z.2.2) (v,p.S.a v):=continuousAt_snd.snd
  filter_upwards [hc.eventually hP,hc.eventually h,hc.eventually p.rails,b.near_zone (M:=M) hL hR,
    b.near_zone (M:=M) hL hr.2,hz.eventually_const_lt b.near.self_of_nhds.high] with z hw hb hp h₁ h₂ hs G hf hg hx hy
  have hm:=inside hb.band hf hp hx hs hy
  have ha:=h₁ hm
  have hy:=h₂ hm
  have hk (t:ℝ) (ht:t∈Ioo 0 r):s.y (z.1,t)∈Ioo 0 (decode z.1).A ∧ s.z (z.1,t)∈Ioo 0 (decode z.1).A:=
    hh (show (z.1,t)∈P ×ˢ T from ⟨hw,he ⟨hr.1.trans ht.1,ht.2⟩⟩)
  obtain ⟨t,u,_,_,he,hf⟩:=hb.visits ha
  rw [Strand.March.back] at hf
  have hl:=(hk _ hy.2.1).1
  have hr:=(hk _ hy.2.2.1).2
  have heq:=hx.bottom _ _ hl.1 hl.2 hr.1 hr.2 (he ▸ travels hg hx.mem t) (hf ▸ travels hg hx.mem (-u))
  have hj:=hb.more ha
  rw [jump,heq,sub_self] at hj
  linarith only [hj,mul_pos hL ha.2.1.1]
end Signal
end Scene

end Chambers.Sct.Jump.Wire.Flex