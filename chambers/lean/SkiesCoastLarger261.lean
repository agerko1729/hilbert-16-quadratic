import SkiesCoastShore261
open Set
noncomputable section
namespace Chambers.Skies.Median.Pole
open Chambers.Affine Trine
variable {w:Data} {p:Pole w}
namespace Shore
variable (h:p.Shore)
include h
theorem balance:∃d>0,h.par.θ*d= -p.σ*w.m:=by
  let c:=p.c
  let q:=c.q
  have hq:0<q:=h.incl
  have hk:q<1:=h.smaller
  have hb:c.B≠0:=h.ray.B_ne
  have hh:(1-q)≠0:=(sub_pos.mpr hk).ne'
  let H:=c.B^2*((1-q)*(1+2*q)^2)
  have hp:0<H:=by unfold H;positivity
  have he:h.par.θ*H=c.score:=by
    dsimp only [H,q,c,par,FourCycles.Params.θ,FourCycles.Params.k,
      FourCycles.Perko.Chart.Roots.params,FourCycles.Perko.Chart.score]
    change p.c.B≠0 at hb;change 1-p.c.q≠0 at hh;change 0<p.c.q at hq
    field_simp
  have hi:c.score=((2*w.k-1)*q-1)*(w.k-q):=by
    dsimp only [FourCycles.Perko.Chart.score,q,c,Pole.c,Tests.chart,raw]
    rw [mul_pow,p.σsq,one_mul];ring
  have hj:((2*w.k-1)*q-1)*p.l= -w.m:=by
    change ((2*w.k-1)*p.tilt-1)*p.l=_
    rw [sub_mul,mul_assoc,p.t_eq h.h];unfold l j;ring
  have hc:=sub_pos.mpr (hk.trans h.h.k)
  refine ⟨H*(p.σ*p.l)/(w.k-q),div_pos (mul_pos hp (p.large h.h)) hc,?_⟩
  rw [←mul_div_assoc,←mul_assoc,he,hi,div_eq_iff hc.ne']
  linear_combination p.σ*(w.k-q)*hj
theorem larger (hs:0<p.σ*w.m):Ascend.LargerSide h.par:=by
  obtain ⟨d,hd,he⟩:=h.balance
  have ht:=neg_of_mul_neg_left (he.trans_lt (by simpa using hs)) hd.le
  exact ⟨h.head,h.incl,h.smaller,h.contrast,ht⟩
theorem trace_top (hs:0<p.σ*tr w.f w.q):h.par.field.trace (h.val w.q)<0:=by
  rw [h.rate,←mul_div_mul_left _ _ (left_ne_zero_of_mul h.clock.ne)]
  exact div_neg_of_pos_of_neg hs h.clock
theorem ceiling (hs:0<p.σ*w.m) (ht:0<p.σ*tr w.f w.q):Tests.Ceiling (field w.f) w.q:=by
  obtain hh:=ChamberInputs.larger_count h.head h.incl (sub_pos.mpr h.smaller)
    h.contrast (h.larger hs).theta h.top (h.trace_top ht)
  unfold Tests.Ceiling;rw [h.count]
  apply (ENat.lt_add_one_iff (by simp : (2:ℕ∞)≠⊤)).mp
  norm_num;exact lt_of_not_ge hh
end Shore
end Chambers.Skies.Median.Pole