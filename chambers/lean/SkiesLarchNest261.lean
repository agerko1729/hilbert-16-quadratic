import SkiesLarchDrop261
open Set Filter Function
open scoped Topology
noncomputable section
namespace FourCycles.Confinement.Hopf
variable {F:Field} {a:Plane} {n:ℕ}
theorem larch_nest (h:ZeroTrace F a) (hz:F.eval a=0) (P:LyapOrder F a n) (he:P.c<0):
    ∀ᶠd in 𝓝 (Flow.coefficients F,a),(Flow.field d.1).eval d.2=0→0<(Flow.field d.1).trace d.2→
    ∃G,(Flow.field d.1).PeriodicOrbit G∧Surrounds G d.2:=by
  obtain ⟨H⟩:=h.sectionFlow
  obtain ⟨R,hR,hR'⟩:=enclosed h hz
  obtain ⟨L,hL,hnear⟩:=prod_radius ((hasRay H h).and ((Signed.physical H).and (track H h hR)))
  have he' := (((show Continuous (fun r:ℝ=>((Flow.coefficients F,a),r)) by fun_prop).tendsto 0).eventually (Signed.gap_analytic H).eventually_analyticAt).filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))
  obtain ⟨x,hx,hu,hc⟩:=((show ∀ᶠr in 𝓝[>] (0:ℝ),r∈Ioo 0 L from Ioo_mem_nhdsGT hL).and ((outer_sign P h H).and he')).exists
  have hc:ContinuousAt (fun d:Flow.Data=>Signed.gap H (d,x)) (Flow.coefficients F,a):=
    hc.continuousAt.comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl
  have hm:=hc.eventually_lt_const (neg_of_mul_pos_left hu he.le)
  filter_upwards [hnear,near_good h,hR',hm] with d hd hg hm hl he ht
  let f:=Flow.field d.1
  let m:=d.2
  obtain ⟨Y,hY,hp⟩:=((show ∀ᶠr in 𝓝[>] (0:ℝ),r∈Ioo 0 x from Ioo_mem_nhdsGT hx.1).and
    ((source_sign (hg he) ht).filter_mono nhdsWithin_le_nhds)).exists
  have hr(y)(hy:y∈Icc Y x):=hd y (by simpa [abs_of_pos (hY.1.trans_le hy.1)] using hy.2.trans_lt hx.2)
  have hray(y)(hy:y∈Icc Y x):HasRay f m y:=(hr y hy).1 he (hY.1.trans_le hy.1)
  have hh:ContinuousOn (delta f m) (Icc Y x):=
    fun y hy=>(((hray y hy).regular he).1.sub analyticAt_id).continuousAt.continuousWithinAt
  have hl:delta f m x<0:=by
    change rayReturn _ _ _-_<0
    rw [(hr _ ⟨hY.2.le,le_rfl⟩).2.1 hx.1 he]
    exact mul_neg_of_pos_of_neg hx.1 hl
  obtain ⟨r,hs,heq⟩:=intermediate_value_Icc' hY.2.le hh ⟨hl.le,(hp (hray _ ⟨le_rfl,hY.2.le⟩)).le⟩
  have hpos:=hY.1.trans_le hs.1
  have hz:=(hr r hs).2.1 hpos he
  change delta f m r = _ at hz
  have hgap:Signed.gap H (d,r)=0:=(mul_eq_zero.mp (hz.symm.trans heq)).resolve_left hpos.ne'
  obtain ⟨G,hG,hP⟩:=(hray r hs).orbit he (sub_eq_zero.mp heq)
  have hv:launch m r∈G:=(hG.symm.subset (mem_singleton _)).1
  exact ⟨G,hP.periodic,hm he _ hP.periodic (((hr r hs).2.2 he _ hP.periodic hv).2 ((root_iff H _ hpos.ne').1 hgap))⟩
end FourCycles.Confinement.Hopf