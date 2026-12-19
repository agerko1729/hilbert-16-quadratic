import SkiesCoastTip261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast
open FourCycles (Params)
open FourCycles.Saddle (chart)
variable {p:Params} {m:Plane}
theorem large_stable (h:Ascend.LargerSide p) (he:p.field.eval m=0)
    (hy:0<m.2) (ht:p.field.trace m<0):Sct.Stable p.field m:=by
  by_cases hm:m∈p.field.marks
  swap
  · intro _ G hG P x hP _
    exact hm ⟨G,Ascend.strong_orbit hP.1 he (chart p).hor_T ht.ne hG⟩
  rcases le_or_gt 0 p.β with hb|hb
  · obtain ⟨_,hu⟩:=ChamberInputs.larger_sink_curvature h.pos h.left (sub_pos.mpr h.right) h.theta hb hy ht hm
    intro hr
    apply Sct.clean_fold (large_near h hy ht) one_ne_zero _ he hy hr
    intro x hx hh hd
    rw [one_mul]
    have hz:Sct.Hit (chart p) m x:=⟨he,hy,hx,hh⟩
    have hw:=FourCycles.Perko.Chart.tipped_ray_of_hit hz.zero hz.upper hz.pos hz.tipped
    rw [FourCycles.Perko.Chart.tipped_zero] at hw
    exact hu m x ⟨he,hy,hw,FourCycles.rayReturn_eq hx hh⟩ hd
  obtain ⟨d,_,hQ,hB⟩:=ChamberInputs.larger_node h.pos h.left (sub_pos.mpr h.right) h.contrast h.theta
  obtain ⟨w,hp,hL,_,hv,ha,hh⟩:=ChamberInputs.larger_sink_below d hQ hB hb hm hy ht
  apply Sct.Stable.oblique d
  apply Sct.Stable.both w
  have hj:w.params.field.trace (w.change.map (d.change.map m))≠0:=by
    rw [w.trace,d.trace];exact div_ne_zero ht.ne (mul_ne_zero (neg_ne_zero.mpr hB.ne) w.hr.ne')
  exact Sct.Damp.below_clean hp hQ hL hv (w.change.equilibrium (d.change.equilibrium he)) ha hh hj
end Chambers.Skies.Median.Coast
namespace Chambers.Skies.Median.Pole.Shore
open Chambers.Affine Trine
variable {w:Data} {p:Pole w} (h:p.Shore)
include h
theorem stable (he:0<p.σ*w.m) (ht:0<p.σ*tr w.f w.q):Sct.Stable (field w.f) w.q:=by
  have hs:Sct.Stable p.c.field p.center:=Sct.Stable.roots h.ray
    (Coast.large_stable (h.larger he) (h.zero h.h.zn.2.1) h.top (h.trace_top ht))
  unfold c at hs;rw [←Tests.spec] at hs
  apply Sct.Stable.pull (H:=field p.raw.make) (A:=p.M) (u:=p.off) _ hs
  simp only [Perturb.coefficients_field];exact p.frame h.h
end Chambers.Skies.Median.Pole.Shore