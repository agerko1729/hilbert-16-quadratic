import ReefBase261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Reef
open Offset (Raw)
variable {q B C d τ:ℝ}
open FourCycles.Confinement (Signed ZeroTrace HasRay LyapOrder)
variable {z:Space} {w:Site} {i:Kind}
namespace Base
variable {x:Site}
structure Clean (x:Site):Prop where
  lo: -(1/2)<a x
  hi:a x<0
  large:0<h x
  high:0<test x
  flat:t x=0
  pure:Hopf.first (run x) mark=0
namespace Clean
variable (hc:Clean x)
include hc
theorem rule₁:(1+2*a x+b x)*(a x+(c x+b x+a x-1)/h x)=1+2*a x:=by
  have ha:=hc.pure
  rw [run,hc.flat,first hc.large,div_eq_zero_iff] at ha
  exact sub_eq_zero.mp (ha.resolve_right (Real.sqrt_pos.mpr hc.large).ne')
theorem valid:Valid x:=by
  refine ⟨hc.lo,hc.hi,hc.large,?_⟩
  intro he
  have hb:=hc.rule₁
  rw [he,zero_mul] at hb
  linarith only [hc.lo,hb]
theorem right:1-a x-b x+h x*(j x-a x)=c x:=by
  have ha:a x+(c x+b x+a x-1)/h x=j x:=(eq_div_iff hc.valid.nz).mpr (by rw [mul_comm,hc.rule₁])
  have hb:=hc.large
  rw [←ha];field_simp;ring
theorem silent:e x=0:=by simp [e,hc.right]
theorem ready:pack x=axis (pack x).1:=by
  unfold axis pack
  rw [hc.flat,hc.silent]
theorem hit:Home (pack x).1:=by
  unfold Home;rw [←hc.ready];exact hc.valid.active
theorem side:0<(V (pack x).1-Q (pack x).1)*W (pack x).1:=by
  have hh:=hc.valid.active.score
  change (1-a x)*(1+2*a x)^2*rise (pack x)+a x*(1+a x)*bend (pack x)^2=_ at hh
  rw [hc.valid.fixBend,hc.valid.fixRise (.inr hc.right)] at hh
  have ht:=hc.high
  unfold test at ht
  rw [hh] at ht
  exact pos_of_mul_pos_left ht (sq_nonneg _)
theorem nonflat:v x≠0:=right_ne_zero_of_mul hc.side.ne'
theorem law:Hopf.second (run x) mark=
    T (pack x).1*(5*V (pack x).1-T (pack x).1)*W (pack x).1/
     (48*V (pack x).1^2*h x*Real.sqrt (h x)):=by
  have he:=hc.hit.second
  rw [S,←hc.ready,hc.valid.works hc.nonflat,hc.valid.fixHeight] at he
  exact he
theorem choose (hb:0<b x → 0<Hopf.second (run x) mark):∃ i,(pack x).1∈Domain i:=by
  let z:=(pack x).1
  have ha:0<W z+1+Q z-2*V z:=by simpa only [size,axis,u,add_zero,z] using hc.hit.pos
  have ht:0<T z:=hc.valid.ratio
  have hs:V z≠0:=hc.hit.branch
  have hp:V z=j x:=sub_eq_self.mpr hc.silent
  have hq:Q z<0:=hc.hi
  rcases mul_pos_iff.mp hc.side with ⟨hw,hk⟩|⟨hw,hk⟩
  · rcases hs.lt_or_gt with hs|hs
    · exact ⟨.right,hc.lo,hq,ha,(sub_pos.mp hw).le,hs,hk⟩
    refine ⟨.low,hc.lo,hq,ha,?_,hk⟩
    change T z<5*V z
    by_contra! he
    have hl:V z<1:=by unfold T at he;linarith only [he,hq]
    have hi:0<b x:=by
      rw [←hc.valid.fixBend,bend,rule,←hp,sub_pos,lt_div_iff₀ hs]
      exact mul_lt_of_lt_one_right ht hl
    apply (hb hi).not_ge
    rw [hc.law]
    have hd:=hc.large
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr he)) hk.le) (by positivity)
  exact ⟨.left,hc.lo,hq,ha,(sub_neg.mp hw).le,hk⟩
end Clean
end Base
end Chambers.Rock.Reef