import CrestOnly261
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Crest
open FourCycles (Params)
open FourCycles.Confinement (slope slope_deriv c₁ c₂ det_eq)
open Ascend.Basin (Area Patch code form)
variable {p:Params} {y u:ℝ}
namespace Below
variable {m:Plane}

def scale (p:Params) (u y:ℝ):=p.C+p.q*p.A*p.t^2/(u*y)-p.β/((1+u)*(1+y))
def extra (p:Params) (u:ℝ):=p.α*p.A/(u-p.A)
theorem regular (hy:0<y) (hu:0<u):ContDiffAt ℝ 2 (scale p u) y:=by unfold scale;fun_prop (disch:=positivity)
set_option maxHeartbeats 1500000 in
theorem lump (ha:0<p.A) (hu:p.A<u) (hr:p.R u=0) (hy:0<y):
    y*p.R y=(y-u)*(1+y)*((y-p.A)*scale p u y+extra p u):=by
  have hd:=ha.trans hu
  have hh:=sub_pos.mpr hu
  have he:y*p.R y-u*(y-p.A)*(1+y)*p.R u/((u-p.A)*(1+u))=
      (y-u)*(1+y)*((y-p.A)*scale p u y+extra p u):=by
    unfold scale extra Params.β Params.α Params.R
    simp only [p.xNull_eq]
    field_simp;ring
  simpa only [hr,mul_zero,zero_div,sub_zero] using he
theorem up (h:Area p) (hq:p.q<0) (hu:0<u):StrictMonoOn (scale p u) (Ioi 0):=by
  have hv:p.q*p.A*p.t^2<0:=mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hq h.pos) (sq_pos_of_pos h.t_pos)
  have ht:=h.theta.trans h.back
  intro a ha b hb he
  change 0<a at ha
  change 0<b at hb
  unfold scale
  have hf:p.q*p.A*p.t^2/(u*a)<p.q*p.A*p.t^2/(u*b):=(div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    (mul_lt_mul_of_neg_left (mul_lt_mul_of_pos_left he hu) hv)
  have hl:p.β/((1+u)*(1+b))≤p.β/((1+u)*(1+a)):=by gcongr
  linarith only [hf,hl]
theorem first (h:Area p) (hu:p.A<u) (hr:p.R u=0) (he:p.α=0):0<scale p u p.A:=by
  have hR:p.R p.A=0:=by
    have hh:1+p.A≠0:=by linarith only [h.pos]
    simpa [Params.α,div_eq_zero_iff,hh] using he
  let H:=fun y:ℝ=>(y-u)*(1+y)*scale p u y
  have hh:DifferentiableAt ℝ H p.A:=by
    exact ((differentiableAt_id.sub_const _).mul (differentiableAt_id.const_add _)).mul
      ((regular h.pos (h.pos.trans hu)).differentiableAt (by norm_num))
  have hp:(fun y:ℝ=>y*p.R y)=ᶠ[𝓝 p.A] fun y=>(y-p.A)*H y:=by
    filter_upwards [Ioi_mem_nhds h.pos] with y hy
    rw [lump h.pos hu hr hy];simp [extra,he,H];ring
  have h₁:HasDerivAt (fun y=>y*p.R y) (p.A*slope p p.A) p.A:=by
    simpa [hR] using! (hasDerivAt_id p.A).fun_mul (slope_deriv p h.pos.ne')
  have h₂:HasDerivAt (fun y=>(y-p.A)*H y) (H p.A) p.A:=by
    simpa using! ((hasDerivAt_id p.A).sub_const p.A).fun_mul hh.hasDerivAt
  have hv:=h₁.unique (h₂.congr_of_eventuallyEq hp)
  have hz:H p.A<0:=hv ▸ mul_neg_of_pos_of_neg h.pos h.end_slope
  exact pos_of_mul_neg_right hz (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu.le) (by linarith [h.pos]))
theorem ready (h:Area p) (hq:p.q<0) (hu:p.A<u) (hr:p.R u=0)
    (hm:p.field.eval m=0) (hy:0<m.2) (ht:p.field.trace m≤0):0<scale p u p.A:=by
  rcases h.alpha.eq_or_lt with he|he
  · exact first h hu hr he.symm
  have ha:m.2≤p.A:=le_of_not_gt fun hh=>ht.not_gt ((up_trace h hm hy).mpr hh)
  have ha':m.2<u:=ha.trans_lt hu
  have hh:=lump h.pos hu hr hy
  rw [(Tests.data h.range hm hy).1,mul_zero] at hh
  have hg:= (mul_eq_zero.mp hh.symm).resolve_left (mul_ne_zero (sub_ne_zero.mpr ha'.ne) (by positivity))
  have hv:0<extra p u:=div_pos (mul_pos he h.pos) (sub_pos.mpr hu)
  have hs:0<scale p u m.2:=pos_of_mul_neg_right (by linarith only [hg,hv]) (sub_nonpos.mpr ha)
  exact hs.trans_le ((up h hq (hy.trans ha')).monotoneOn hy h.pos ha)
end Below
end Chambers.Crest