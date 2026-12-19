import HingeSwitch261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
open Wheel (Guard RegularRim inner rim)
open Wheel.Wash (peg circle recenter)
open FourCycles Confinement One.Stable
variable {K G:Set Plane}
open Ascend (hits)
open Rock (D Switch)
open Ascend.Basin.Vale (passes passage)
variable {l a b u:ℝ}
open Ascend
theorem Guide.rise (w:Guide f m) (hx:x∈hits (field f) m) (hd:0<deriv (gap f m) x):Pair f m:=by
  have hb:=w.upto hx
  have hg:=w.good
  have ht:0<(field f).trace m:=(field_trace ..).trans_gt w.hs.2.1
  have ha:=eventually_nhdsWithin_sign_eq_of_deriv_pos hd hx.2
  obtain ⟨b,hh',hu⟩:=((ha.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hx.1.pos)).exists
  rw [sign_neg (sub_neg.mpr hu.2)] at hh'
  have hp:=sign_eq_neg_one_iff.mp hh'
  obtain ⟨a,hk,h⟩:=(((source_sign hg ht).filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hu.1)).exists
  have hl:Fall f m a b:=⟨h.2,fun y hy=>hb y ⟨h.1.trans_le hy.1,hy.2.trans hu.2.le⟩,
    hk (hb _ ⟨h.1,(h.2.trans hu.2).le⟩),hp⟩
  have hv:∀ᶠy in 𝓝 x,HasRay (field f) m y:=(continuousAt_const.prodMk continuousAt_id).eventually (passes hg.1 hx.1).2
  obtain ⟨l,r,hv,hr⟩:=mem_nhds_iff_exists_Ioo_subset.mp hv
  obtain ⟨c,hh',hc⟩:=((ha.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hv.2)).exists
  rw [sign_pos (sub_pos.mpr hc.1)] at hh'
  refine ⟨a,b,c,hl,hu.2.trans hc.1,?_,sign_eq_one_iff.mp hh'⟩
  intro y hy
  rcases le_total y x with ht|ht
  · exact hb y ⟨hu.1.trans_le hy.1,ht⟩
  exact hr ⟨hv.1.trans_le ht,hy.2.trans_lt hc.2⟩

theorem Guide.reach (w:Guide f m) (hg:(field f).PeriodicOrbit G):
    ∃x∈hits (field f) m,launch m x∈G:=by
  obtain ⟨u,_,hu,he⟩:=launches hg (w.room.surround hg)
  exact ⟨_,fixed (w.rim hg) hg hu (he true),he true⟩
theorem Guide.turn (w:Guide f m) (hx:x∈hits (field f) m) (hy:y∈hits (field f) m)
    (h:x<y) (hf:f∈U):Pair f m:=by
  have hr (t:ℝ) (ht:t∈Icc x y):=w.upto hy t ⟨hx.1.pos.trans_le ht.1,ht.2⟩
  have ha:∀t∈Icc x y,AnalyticAt ℝ (gap f m) t:=fun t ht=>((hr t ht).regular w.good.1).1.sub analyticAt_id
  obtain ⟨t,ht,he,hd⟩:=find_cross true h ha ⟨hx.2.le,hy.2.ge⟩
  have hh:t∈hits (field f) m:=⟨hr t ht,he⟩
  have hn:=Rock.simple_hit (nonneutral hf) w.good.1 hh
  exact w.rise hh (lt_of_le_of_ne hd hn.symm)
theorem Guide.pair (w:Guide f m) (hf:f∈U) (hh:2≤(sizes f m).2):Pair f m:=by
  have h:¬((field f).nest m).encard≤1:=by intro h;have ht:=hh.trans h;norm_num at ht
  rw [encard_le_one_iff] at h
  push Not at h
  obtain ⟨A,B,hA,hB,hn⟩:=h
  obtain ⟨x,hx,hx'⟩:=w.reach hA.1.1
  obtain ⟨y,hy,hy'⟩:=w.reach hB.1.1
  rcases lt_trichotomy x y with h|rfl|h
  · exact w.turn hx hy h hf
  · exact (hn (hA.1.1.eq_of_mem hB.1.1 hx' hy')).elim
  exact w.turn hy hx h hf

end Chambers.Hinge
