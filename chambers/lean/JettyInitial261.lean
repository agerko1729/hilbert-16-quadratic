import JettyDuo261
import JettyRegular261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Jetty
open FourCycles Saddle Restoration Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
variable {p:Params} {m:Plane} {x y L I J:ℝ}
namespace Pair
variable (w:Pair p m)
include w
theorem dip: ∃ L I J,Curl p m L I J ∧ I<w.c ∧ w.c<J:=by
  obtain ⟨L,R,hL,hl,hr,hleft,_,hret⟩:=sink_window w.mid w.sink w.low.ray.pos w.lc.le
  have hplus:∀ᶠ t in 𝓝[>] w.l,0<δ p m t:=by
    have ht:=eventually_nhdsWithin_sign_eq_of_deriv_pos w.slopes.1 (sub_eq_zero.mpr w.low.fix)
    filter_upwards [eventually_mem_nhdsWithin,ht.filter_mono nhdsWithin_le_nhds] with x hx ht
    exact sign_eq_one_iff.mp (ht.trans (sign_pos (sub_pos.mpr hx)))
  have hminus:∀ᶠ t in 𝓝[>] w.c,δ p m t<0:=by
    have ht:=eventually_nhdsWithin_sign_eq_of_deriv_neg w.slopes.2 (sub_eq_zero.mpr w.mid.fix)
    filter_upwards [eventually_mem_nhdsWithin,ht.filter_mono nhdsWithin_le_nhds] with x hx ht
    exact sign_eq_neg_one_iff.mp (ht.trans (sign_neg (sub_neg.mpr hx)))
  obtain ⟨I,hI,hup⟩:=((show ∀ᶠ t in 𝓝[>] w.l,t∈Ioo w.l w.c from Ioo_mem_nhdsGT w.lc).and hplus).exists
  obtain ⟨J,hJ,hdown⟩:=((show ∀ᶠ t in 𝓝[>] w.c,t∈Ioo w.c R from Ioo_mem_nhdsGT hr).and hminus).exists
  exact ⟨L,I,J,⟨w.low.zero,w.low.pos,w.sink,hl.trans hI.1,hI.2.trans hJ.1,
    fun _ h=>hret _ ⟨hL.trans_le h.1,h.2.trans hJ.2.le⟩,hleft,hup,hdown⟩,hI.2,hJ.1⟩
theorem least (h:LeastSide p):LeastBounds p:=by
  obtain ⟨_,_,_,v,_⟩:=w.dip
  exact v.least h
theorem outside (hx:w.c<x) (hh:∀ t∈Icc w.c x,HasRay p.field m t):δ p m x<0:=by
  by_contra! hn
  obtain ⟨t,ht,he,hd⟩:=find_cross true (f:=δ p m) hx
    (fun t ht=>((hh t ht).regular w.low.zero).1.sub analyticAt_id) ⟨(sub_eq_zero.mpr w.mid.fix).le,hn⟩
  have he':t=w.c:=(w.all ⟨hh t ht,he⟩).resolve_left (w.lc.trans_le ht.1).ne'
  exact w.slopes.2.not_ge (he' ▸ hd)
theorem sealed (hc:w.c<J) (hj:Vale.Core p m J):¬Vale.Above p m J:=by
  rintro ⟨R,hR,hr,hv⟩
  apply hv.not_ge
  apply (w.outside (hc.trans hR) ?_).le
  intro t ht;rcases le_total t J with h|h
  · exact hj.2.1 _ ⟨w.mid.ray.pos.trans_le ht.1,h⟩
  exact hr _ ⟨h,ht.2⟩
end Pair
end Chambers.Jetty