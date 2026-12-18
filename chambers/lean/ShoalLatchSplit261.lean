import ShoalBirthSplit261

/-! The nullcline lies strictly between the two saddle branches.
    A periodic orbit crossing it close to the saddle forces
    a positive displacement of the bottom endpoints. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
variable {p:Params}
variable {G:Set Plane} {x:Plane}
theorem cap_below (h:Cap v G x) (hw:High (decode v)) (hm:North v m):x.2<m.2:=by
  by_contra! he
  rcases he.eq_or_lt with he|he
  · exact h.force.ne (he ▸ hm.root hw)
  exact h.force.not_gt (hm.further hw he)
open ChamberTimeIntegral (Column)
open ChamberEndpointVariation (Family move)

open Strand (Fan)
variable {v:Site} {c:Knot v}
namespace Spectacle
variable {p:Board v c} {b:Spectacle v p} {w:Site} {G:Set Plane} {x:Plane}

theorem inside (h:b.Band w) (hw:High (decode w)) (hr:p.Rails w) (hx:Cap w G x)
    (hl:b.l<x.2):x∈b.V w:=by
  have hy:=cap_below hx hw hr.1
  have hh:b.B.Band b.κ b.N (p.spot w) x.2:=
    ⟨h.pos,hy,h.eq,h.center,fun y hi=>h.all _ ⟨hl.le.trans hi.1,hi.2⟩⟩
  obtain ⟨_,⟨l⟩,⟨r⟩⟩:=hr
  obtain ⟨s,hs,he⟩:=r.base hh (r.small.trans hx.height)
  obtain ⟨t,ht,hf⟩:=l.apex hh (l.small.trans hx.height)
  have h₁:=r.down _ hs
  have h₂:=l.down _ ht
  rw [he,scaled,one_smul] at h₁
  rw [hf,scaled,neg_one_smul] at h₂
  have hp:0<x.2:=hw.mode.1.trans hx.height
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
theorem detects:∀ᶠ z:Site×Plane in 𝓝 (v,p.S.a v),∀ G,High (decode z.1) →
    (decode z.1).field.PeriodicOrbit G → Cap z.1 G z.2 → 0<p.gap z.1:=by
  obtain ⟨L,M,R,hL,_,hR,h⟩:=s.bounds
  obtain ⟨P,hP,T,hT,hh⟩:=mem_nhds_prod_iff.mp s.small
  obtain ⟨l,r,hr,he⟩:=mem_nhds_iff_exists_Ioo_subset.mp hT
  have hc:ContinuousAt (Prod.fst:Site×Plane→Site) (v,p.S.a v):=continuousAt_fst
  have hz:ContinuousAt (fun z:Site×Plane=>z.2.2) (v,p.S.a v):=continuousAt_snd.snd
  filter_upwards [hc.eventually hP,hc.eventually h,hc.eventually p.rails,b.near_zone (M:=M) hL hR,
    b.near_zone (M:=M) hL hr.2,hz.eventually_const_lt b.near.self_of_nhds.high] with z hw hb hp h₁ h₂ hs G hf hg hx
  have hm:=inside hb.band hf hp hx hs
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
end Spectacle

end Chambers.Sct.Jump.Shoal
