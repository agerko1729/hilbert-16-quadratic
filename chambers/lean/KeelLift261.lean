import KeelAbove261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Keel
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}

def singly (v:Site) (a:Site→Plane):=vel (F v) (a v)=0 ∧
  ∀z:Plane,0≤z.2 → vel (F v) z=0 → z≠a v → det (F v) z<0
theorem upper (k:Peak v a):∀ᶠ w in 𝓝 v,∀ z:Plane,0≤z.2 → vel (F w) z=0 → z≠a w → det (F w) z<0:=by
  obtain ⟨r,_,hr⟩:=Zeros.uniform_bound (leading_of_good_infinity (infinite_good k.well.mode))
  have hd:0<det (F v) (a v):=k.pos.trans_eq (Ascend.determinant ..)
  obtain ⟨b,hb⟩:=Zeros.branch_exists k.solve.self_of_nhds hd.ne'
  have ht:∀ᶠ w in 𝓝 v,∀ z∈Metric.closedBall (0:Plane) r,0≤z.2 → vel (F w) z=0 → z≠a w → det (F w) z<0:=by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro z _
    have hc:ContinuousAt (fun p:Site×Plane=>(F p.1,p.2)) (v,z):=
      ((works k.q).comp (x:=(v,z)) (f:=Prod.fst) continuousAt_fst).prodMk continuousAt_snd
    by_cases hy:z.2<0
    · filter_upwards [continuousAt_snd.snd.eventually_lt_const hy] with p hp hz
      exact (hp.not_ge hz).elim
    by_cases he:vel (F v) z=0
    swap
    · have ha:Continuous (fun z:Coeff×Plane=>vel z.1 z.2):=by unfold vel hom;fun_prop
      filter_upwards [hc.eventually (ha.continuousAt.eventually_ne he)] with p hp _ he
      exact (hp he).elim
    by_cases hm:z=a v
    · subst z
      have hu:ContinuousAt (fun p:Site×Plane=>(F p.1,a p.1)) (v,a v):=
        ((works k.q).prodMk k.smooth.continuousAt).comp (f:=Prod.fst) (x:=(v,a v)) continuousAt_fst
      filter_upwards [hc.eventually hb.unique,hu.eventually hb.unique,continuousAt_fst.eventually k.solve] with p hp hq hf _ he hn
      exact (hn ((hp he).symm.trans (hq hf))).elim
    have hh:det (F v) z<0:=(Ascend.determinant ..).symm.trans_lt
      (others k.well.bound k.eval k.height k.pos _ (le_of_not_gt hy) hm ((Ascend.evalu ..).trans he))
    filter_upwards [hc.eventually (Zeros.det_continuous.continuousAt.eventually_lt_const hh)] with p hp _ _ _ using hp
  filter_upwards [ht,(works k.q).eventually hr] with w ht hr z hy he using ht z (hr he) hy he


theorem sole (k:Peak v a):∀ᶠ w in 𝓝 v,singly w a:=k.solve.and (upper k)
theorem singly.surrounds (k:singly v a) {G:Set Plane} (hg:(decode v).field.PeriodicOrbit G) (he:m∈G)
    (hm:0<m.2):Surrounds G (a v):=by
  obtain ⟨p,hp,hs,_⟩:=periodic_orbit_mark hg
  have ht:0<p.2:=by
    obtain ⟨z,hz,hmove,⟨T,hT,hper⟩,heq⟩:=hg
    let L:Loop (decode v).field:=⟨z,hz,hmove,T,hT,hper⟩
    have hh:Surrounds (Set.range L.z) p:=heq.symm ▸ hs
    obtain ⟨t,ht⟩:=(Saddle.hor.surrounds_level hh).1
    rcases Perko.Chart.half_plane (c:=Saddle.chart (decode v)) L with hu|hl
    · exact (hu t).trans (by simpa only [Perko.Chart.height] using ht)
    obtain ⟨t,hh⟩:=heq.symm.subset he
    exact ((hl t).not_gt (show 0<(L.z t).2 from hm.trans_eq (congrArg Prod.snd hh.symm))).elim
  have h:p=a v:=by
    by_contra h
    exact (good_det hp).not_gt ((Ascend.determinant ..).trans_lt (k.2 _ ht.le ((Ascend.evalu ..).symm.trans hp.1) h))
  rwa [h] at hs
end Chambers.Sct.Jump.Shoal.Keel
