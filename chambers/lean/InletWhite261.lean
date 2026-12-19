import InletOar261

/-! A scalar correction supported by the two saddle
    secants replaces the moving-coordinate boundary term. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
open Chambers.Sct.Inlet.Hit (Q Y)
variable (a:Sheet) (i c:ℝ)
def X (p:Plane):=1/Y p
def tide (p:Plane):=Q p*X p
def knot (p:Plane):=X p*a.wall p/(a.v-X p)
def sinkW (p:Plane):=Y p ^2*a.wall p*a.yk i (X p)
def sW (t:ℝ) (p:Plane):=a.firstW t p + a.pace/(a.ck i)*a.sinkW i p
def resp (p:Plane):=a.pace/(a.ck i)*Y p ^4*(a.v-X p)^2*a.weight i (X p) c (a.knot p)
def gone (t:ℝ) (p:Plane):=Y p ^2*((a.side t p + 2*tide p*a.wall p)*a.yk i (X p) -
    X p*tide p*a.wall p*a.yk' i (X p))
theorem traceW (hp:Y p≠0):tr (a.F t) p=a.drift p+(1+a.q)*tide p+Y p*(a.σ t-a.wk (X p)):=by
  unfold tide wk X;field_simp
  simp [F,tr,drift,σ,B,Q,Y];ring
theorem wetW (hp:Y p≠0):tide p*X p=a.wall p*X p-(a.v-X p)*(X p-a.u):=by
  unfold tide X;field_simp
  simp [Q,Y,wall];ring
theorem dyk {z:ℝ→ℝ} {b s:ℝ} (hz:HasDerivAt z b s):HasDerivAt (a.yk i ∘ z) (a.yk' i (z s)*b) s:=by
  have du:=hz.sub_const i
  have dp:HasDerivAt (a.φ i ∘ z) _ _:=((du.const_mul (a.nk i)).const_add (2*i*(a.v-i)))
  refine ((du.fun_mul (hz.const_sub a.v)).fun_mul dp).congr_deriv ?_
  simp only [yk',comp_apply];ring
theorem dsinkW {z:ℝ→Plane} (hz:HasDerivAt z (vel (a.F t) (z s)) s) (hp:Y (z s)≠0):
    HasDerivAt (a.sinkW i ∘ z) (a.gone i t (z s)) s:=by
  have hd:HasDerivAt (fun s=>(z s).2) _ _:=hz.snd
  rw [a.transverse] at hd
  have dY:HasDerivAt (Y ∘ z) (Q (z s)) s:=hd.const_add 1
  have dX:HasDerivAt (X ∘ z) _ _:=(hasDerivAt_const s 1).div dY hp
  refine (((dY.fun_pow 2).fun_mul (a.rate_wall hz)).fun_mul (a.dyk i dX)).congr_deriv ?_
  simp only [gone,comp_apply,tide,X];field_simp;ring
def actW (p:Plane):=tide p*a.wall p*((X p-i)^2*a.pk i (X p))+
    (a.wall p*(a.wk (X p)-a.wk i)+a.wk i*tide p)*Y p*a.yk i (X p)+c*a.ck i*a.wk i*(tide p)^2
theorem adjust (he:a.wk i=a.σ t) (hy:Y p≠0):
    a.gone i t p=tr (a.F t) p*a.sinkW i p+
    a.ck i*Q p*(gap a.v p*a.wall p-c*a.σ t*Q p)+Y p^2*a.actW i c p:=by
  have hx:a.side t p=a.drift p*a.wall p+a.σ t*Q p:=by rw [side,a.transverse];rfl
  have hu:gap a.v p= -(a.v-X p)*Y p:=by unfold X;field_simp;unfold gap Y;ring
  have hv:Q p=tide p*Y p:=by unfold tide X;field_simp
  unfold gone sinkW actW
  rw [a.traceW hy,hx,hu,hv,he,←a.aq]
  ring
theorem whiten (hy:Y p≠0) (hv:X p<a.v):a.actW i c p=Y p^2*(a.v-X p)^2*a.weight i (X p) c (a.knot p):=by
  have hw:a.wall p=Y p*(a.v-X p)*a.knot p:=by
    unfold knot
    rw [mul_assoc,mul_div_cancel₀ _ (sub_pos.mpr hv).ne']
    unfold X;field_simp
  have hh:tide p=Y p*(a.v-X p)*(a.knot p-(X p-a.u)):=by
    have he:=a.wetW hy
    have hx:X p*Y p=1:=by unfold X;field_simp
    rw [hw] at he
    linear_combination Y p*he+(Y p*(a.v-X p)*a.knot p-tide p)*hx
  unfold actW weight
  rw [hw,hh,a.af]
  unfold yk mk
  ring
theorem adjointW (he:a.wk i=a.σ t) (hi:a.ck i≠0) (hv:1<a.v)
    {z:ℝ→Plane} (hz:HasDerivAt z (vel (a.F t) (z s)) s) (hy:Y (z s)≠0) (hx:X (z s)<a.v):
    HasDerivAt (a.sW i t ∘ z) (tr (a.F t) (z s)*a.sW i t (z s)+
      wedge (vel (a.oar t c) (z s)) (vel (a.F t) (z s))+a.resp i c (z s)) s:=by
  refine ((a.dfirstW hz).fun_add ((a.dsinkW i hz hy).const_mul (a.pace/a.ck i))).congr_deriv ?_
  rw [a.adjust i c he hy,a.whiten i c hy hx,a.oar_prop c hv]
  unfold sW resp fluxW;field_simp;ring
end Sheet
end Chambers.Sct.Inlet
