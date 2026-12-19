import ZephyrCliffClear261
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.Dune.Zephyr.Cliff
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open Bautin (model)
open Bautin.Sky (Flight Tent Mismatch)
local notation "ChartZ" => Shelf.Site
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
local notation "Δ" => Duets.D
variable {p c:Params} {f:Coeff} {m z:Plane} {x y t L s:ℝ} {v:ChartZ}

open Stream.Rill (pt)
open Arch.Arc.Loom (Scene scene)
def Tall (L:ℝ) (v:ChartZ):=∀m r,L≤r→Cross (param v) m r→0<deriv (Δ (param v) m) r
theorem sees (w:Air p) (hz:Ascend.score p=0) (hx:Cross p m x):
    ∀ᶠv in 𝓝 (pt p x),Good (param v.1)→∀z,Cross (param v.1) z v.2→0<deriv (Δ (param v.1) z) v.2:=by
  have hr:=w.toGood.rest w.level
  have hv:m=vertex p:=w.toSun.upper_eq w.pure w.pos hr.zero hx.pos hx.zero
  subst m
  obtain ⟨g⟩:=scene w.toSun hx.pos hx.zero hr.positive
  have hg:AnalyticAt ℝ g.gap (codeP p,x):=(g.reg w.toSun hx.ray hx.zero).1
  have hh:0<g.slope (codeP p,x):=(g.slope_here hg).symm.trans_gt (Stream.Rill.eq_hot hr w.angle hz hx)
  have hc:ContinuousAt g.slope (codeP p,x):=hg.fderiv.continuousAt.clm_apply continuousAt_const
  have hp:0<(g.mark (codeP p)).2:=by rw [g.point];exact w.pos
  filter_upwards [hc.eventually_const_lt hh,hg.eventually_analyticAt,
    continuousAt_fst.eventually g.solved,continuousAt_fst.eventually (g.smooth.continuousAt.snd.eventually_const_lt hp)] with v hs hg he hy hu z hz
  rw [hu.toSun.upper_eq hu.pure hy he hz.pos hz.zero]
  exact (g.slope_eq hg.differentiableAt).trans_gt hs
theorem tall (w:Air p) (ha:Basin.Area p) (hz:Ascend.score p=0) (hL:0<L):
    ∀ᶠv in 𝓝 (codeP p),Open (param v)→v.2.2.2<0→Tall L v:=by
  by_contra hn
  have hf:codeP p∈closure {v|Open (param v)∧v.2.2.2<0∧∃m r,L≤r∧Cross (param v) m r∧deriv (Δ (param v) m) r≤0}:=by
    apply mem_closure_iff_frequently.mpr
    apply (Filter.not_eventually.mp hn).mono
    intro v hv;unfold Tall at hv;push Not at hv;exact hv
  obtain ⟨z,hg,ht⟩:=mem_closure_iff_seq_limit.mp hf
  choose m r hl hh hd using fun i=>(hg i).2.2
  let c:=fun i=>param (z i)
  have he:∀i,Basin.Area (c i):=by
    intro i
    have hw:Open (param (z i)):=(hg i).1
    have hi: (param (z i)).field.trace (m i)<0:=hw.toGood.heat (b:=true) (hh i).pos (hh i).zero (by
      rw [height_eq hw.range,Shelf.height_form];exact (hg i).2.1)
    exact Braid.region hw.toSun hw.angle hw.away.le (hh i) hi (hd i)
  have hT:Tendsto (fun i=>codeP (c i)) atTop (𝓝 (codeP p)):=by simpa only [c,Shelf.record] using ht
  obtain ⟨a,x,_,hj,hx⟩:=Braid.tight w.toSun ha (fun i=>(hg i).1.toSun) he hT hh hd
  rcases hx with ⟨rfl,_⟩|hx
  · have hc:∀ᶠq in 𝓝 (pt p 0),q.2<L:=continuousAt_snd.eventually_lt_const hL
    obtain ⟨_,⟨n,rfl⟩,hn⟩:=((mem_closure_iff_frequently.mp hj).and_eventually hc).exists
    exact hn.not_ge (hl n)
  obtain ⟨_,⟨n,rfl⟩,hn⟩:=((mem_closure_iff_frequently.mp hj).and_eventually (sees w hz hx)).exists
  simp only [pt,Shelf.recover] at hn
  exact (hn (hg n).1.toGood _ (hh n)).not_ge (hd n)
end Chambers.Ascend.Dune.Zephyr.Cliff