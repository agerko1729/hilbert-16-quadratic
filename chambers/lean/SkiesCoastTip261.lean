import SkiesCoastRepel261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast
open FourCycles (Params)
open FourCycles.Saddle (chart)
variable {p:Params} {m:Plane} {c:Sct.RChart}
theorem large_count (hq:0<c.q) (hk:c.q<1) (hb:0<c.B) (hg:0<c.g)
    (hd:0<c.B^2+4*(1-c.q)*c.C) (hs:c.score<0) (hy:0<m.2) (ht:c.field.trace m<0):Tests.Ceiling c.field m:=by
  obtain ⟨w⟩:Nonempty c.Roots:=Tests.roots (p:=Sct.raw c)
    (mul_pos (mul_pos hb (show 0<1+2*c.q by positivity)) hg)
  have hw:Ascend.LargerSide w.params:=by
    refine ⟨div_pos w.hr w.hs,hq,hk,?_,Ascend.score_strict w hq hk hs⟩
    change 0<1+4*(1-c.q)*(c.C/c.B^2)
    rw [show 1+4*(1-c.q)*(c.C/c.B^2)=(c.B^2+4*(1-c.q)*c.C)/c.B^2 by field_simp]
    exact div_pos hd (sq_pos_of_pos hb)
  have he:w.params.field.trace (w.change.map m)<0:=by
    rw [w.trace];exact div_neg_of_neg_of_pos ht (mul_pos hb w.hs)
  unfold Tests.Ceiling;rw [w.change.nest_count]
  apply (ENat.lt_add_one_iff (by simp : (2:ℕ∞) ≠ ⊤)).mp
  exact lt_of_not_ge (ChamberInputs.larger_count hw.pos hw.left (sub_pos.mpr hw.right)
    hw.contrast hw.theta (Tests.Roots.mot w hy) he)
theorem large_near (h:Ascend.LargerSide p) (hy:0<m.2) (ht:p.field.trace m<0):Sct.nearBound (chart p) m:=by
  let c:=chart p
  have hs:c.score<0:=by
    have he:0<1+2*p.q:=by linarith only [h.left]
    have hq:=h.left;have hk:=sub_pos.mpr h.right
    rw [show c.score=p.θ*((1-p.q)*(1+2*p.q)^2) by
      dsimp only [FourCycles.Perko.Chart.score,c,chart,Params.θ,Params.k];field_simp]
    exact mul_neg_of_neg_of_pos h.theta (by positivity)
  have hd:0<c.B^2+4*(1-c.q)*c.C:=by simpa only [c,chart,one_pow,Params.k] using h.contrast
  have hv:c.field.trace m<0:=ht
  have ha:Continuous (fun t=>(c.tipped t).field.trace m):=by
    unfold FourCycles.Perko.Chart.tipped FourCycles.Perko.Chart.field FourCycles.Field.trace
      FourCycles.Poly.dx FourCycles.Poly.dy;fun_prop
  have hb:Continuous (fun t=>(c.tipped t).B):=by unfold FourCycles.Perko.Chart.tipped;fun_prop
  have hc:Continuous (fun t=>(c.tipped t).score):=by unfold FourCycles.Perko.Chart.score FourCycles.Perko.Chart.tipped;fun_prop
  have hh:Continuous (fun t=>(c.tipped t).B^2+4*(1-c.q)*c.C):=by fun_prop
  have hp:0<c.B:=zero_lt_one
  filter_upwards [ha.continuousAt.eventually_lt_const (show (c.tipped 0).field.trace m<0 by simpa using hv),
    hb.continuousAt.eventually_const_lt (show 0<(c.tipped 0).B by simpa using hp),
    hc.continuousAt.eventually_lt_const (show (c.tipped 0).score<0 by simpa using hs),
    hh.continuousAt.eventually_const_lt (show 0<(c.tipped 0).B^2+4*(1-c.q)*c.C by simpa using hd)] with t ht hb hs hd
  exact ⟨ht.ne,large_count (c:=c.tipped t) h.left h.right hb h.g_pos hd hs hy ht⟩
end Chambers.Skies.Median.Coast