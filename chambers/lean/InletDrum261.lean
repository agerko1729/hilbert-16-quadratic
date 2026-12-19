import InletSail261
import InletCap261

/-! On crossing the zero weak secant velocity, keep the active
    saddle product fixed and the actual secant velocity positive. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable (a:Sheet) (c i t:ℝ)
def sideW (x:ℝ):=a.v+(a.w-a.v)*(a.v-1)/(a.v-x)
def excess (x:ℝ):=a.σ t*Real.exp (-c*a.q*(x-1+a.sideW x-a.w))
def turnW (x:ℝ):Sheet:=((a.q,a.u/x),(a.v/x,a.sideW x/x))
def slideW (x:ℝ):=(a.excess c t x-a.wk x)/x^2
def passW (x:ℝ):Steps:=(a.turnW x,a.slideW c t x)
def safeW (r:ℝ):=a.passW c t (max (1/2) (min ((i+a.v)/2) (1+r)))
theorem csafe (hi:1< i) (hv:i<a.v):Continuous (a.safeW c i t):=by
  apply continuous_iff_continuousAt.mpr
  intro r
  let u:=fun r:ℝ=>max (1/2) (min ((i+a.v)/2) (1+r))
  have h:0<u r:=lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_left ..)
  have he:u r<a.v:=max_lt (by linarith only [hi,hv]) ((min_le_left ..).trans_lt (by linarith only [hv]))
  have he: a.v-u r≠0:=(sub_pos.mpr he).ne'
  have hl: u r≠0:=h.ne'
  have hh: u r^2≠0:=pow_ne_zero _ hl
  have hu:Continuous u:=by unfold u;fun_prop
  change ContinuousAt (fun r=>a.passW c t (u r)) r
  unfold passW turnW slideW excess wk sideW;fun_prop
theorem coincide (hr:1/2<1+x) (hh:1+x<(i+a.v)/2):a.safeW c i t x=a.passW c t (1+x):=by
  rw [safeW,min_eq_right hh.le,max_eq_right hr.le]
theorem adjustedW (hv:i<a.v) (hx:x∈Icc 0 (i-1)):a.safeW c i t x=a.passW c t (1+x):=
  a.coincide c i t (by linarith only [hx.1]) (by linarith only [hx.2,hv])
theorem originW (hi:1< i) (hv:i<a.v):a.safeW c i t 0=(a,t):=by
  have he:a.sideW 1=a.w:=by unfold sideW;rw [mul_div_cancel_right₀ _ (sub_pos.mpr (hi.trans hv)).ne'];ring
  rw [a.adjustedW c i t hv ⟨le_rfl,sub_nonneg.mpr hi.le⟩]
  simp [passW,turnW,slideW,excess,he,a.ak,q,u,v,w]
theorem scaledW (hx:0<x):a.Blend (a.turnW x) (1/x):=
  ⟨one_div_pos.mpr hx,rfl,by change a.u/x=1/x*a.u;ring,by change a.v/x=1/x*a.v;ring⟩
theorem weakW (hx:0<x):(a.turnW x).σ 0=a.wk x/x^2:=by
  rw [ak,add_zero,show (1:ℝ)=1/x*x by field_simp,(a.scaledW hx).wk]
  ring
theorem colour (hx:0<x):(a.turnW x).σ (a.slideW c t x)=a.excess c t x/x^2:=by
  have hh:=a.weakW hx
  unfold σ slideW at *
  linear_combination hh
theorem rateV (t:ℝ):a.atTrace a.v t=a.σ t+a.q*(a.w-a.v)*(a.v-1)-a.v*(a.v-a.u):=by unfold atTrace σ B;ring
theorem bareW (hx:0<x) (hv:x<a.v):(a.turnW x).atTrace (a.turnW x).v (a.slideW c t x)=
    (a.atTrace a.v t-a.σ t+a.excess c t x)/x^2:=by
  rw [rateV,rateV,a.colour c t hx]
  change _ + a.q*(a.sideW x/x-a.v/x)*(a.v/x-1)-a.v/x*(a.v/x-a.u/x)=_
  unfold sideW;field_simp [hx.ne',(sub_pos.mpr hv).ne'];ring
theorem slopeW (hv:i<a.v) (hw:a.v<a.w) (hx:x∈Icc 1 i):a.w≤a.sideW x:=by
  unfold sideW
  apply (sub_le_iff_le_add').mp
  rw [le_div_iff₀ (sub_pos.mpr (hx.2.trans_lt hv))]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hx.1 _) (sub_nonneg.mpr hw.le)
variable {a c i t}
theorem Wave.quiet (h:Wave (a,t)) (hv:i<a.v) (hc:0<c) (hx:x∈Icc 1 i):
    0<a.excess c t x ∧ a.excess c t x≤a.σ t:=by
  have he:=a.slopeW i hv h.1.sorted.2.1 hx
  have hn:0≤x-1+a.sideW x-a.w:=by linarith only [hx.1,he]
  have hg:=h.2.2.2
  exact ⟨mul_pos hg (Real.exp_pos _),mul_le_of_le_one_right hg.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) h.1.1.1).le hn))⟩
theorem High.pass (h:High (a,t)) (hv:i<a.v) (hc:0<c) (hx:x∈Icc 1 i)
    (hh:a.wk x≤0) (hg:a.σ t≤a.atTrace a.v t):High (a.passW c t x):=by
  have hu:=h.2.1
  have hw:=h.1.sorted.2.1
  have hk:0<x:=one_pos.trans_le hx.1
  have hl:=sq_pos_of_pos hk
  have hp:=hx.2.trans_lt hv
  have hz:0<a.excess c t x:=(h.wave.quiet hv hc hx).1
  have hr:(a.turnW x).Inner:=⟨div_pos hu.1 hk,(div_lt_one hk).mpr (hu.2.1.trans_le hx.1),(one_lt_div hk).mpr hp⟩
  refine ⟨hr.valid h.1.1 (div_lt_div_of_pos_right (hw.trans_le (a.slopeW i hv hw hx)) hk),hr,
    div_pos (sub_pos.mpr (hh.trans_lt hz)) hl,?_,?_⟩
  · change 0<(a.turnW x).σ (a.slideW c t x)
    rw [a.colour c t hk];exact div_pos hz hl
  change 0<(a.turnW x).atTrace (a.turnW x).v (a.slideW c t x)
  rw [a.bareW c t hk hp];exact div_pos (add_pos_of_nonneg_of_pos (sub_nonneg.mpr hg) hz) hl
end Sheet
end Chambers.Sct.Inlet
