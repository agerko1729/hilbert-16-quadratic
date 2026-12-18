import StrandShrink261

/-! On zero trace, simultaneous pressure toward
    lower A, higher e and away from both joint
    obstructions. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Fade
open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
open ChamberTimeIntegral (Column jDir eDir)
open ChamberResponse (yA ye yj b)
open Wire (vector Panel)
variable {p:Params} {c:Knot v}

def M (p:Params):=p.C+(1+p.q)*p.t^2
def g (p:Params):=p.k*(1+p.A)*(p.θ-p.β*p.f p.p)/p.A
def drift (p:Params):Column:=⟨yA p,ye p-g p,yj p-ChamberResponse.b p⟩
def tangent (p:Params) (X:Column):=(2*p.C*p.A+p.e)*X.A+p.A*X.e+X.j=0

theorem ja (h:Focus.Weak p):p.j=(1+p.q)*p.t^2-p.C*p.A^2-p.e*p.A:=by
  have he:=h.zero
  rw [Params.α,p.R_at_A h.pos.ne' h.den.ne',div_eq_zero_iff] at he
  linarith only [he.resolve_right (by linarith only [h.pos])]
theorem ga (h:Focus.Weak p):g p=p.k*(1+p.A)*p.β*score p/p.A:=by
  unfold score g
  have hb:=h.beta.ne'
  field_simp
theorem controls (h:Focus.Weak p):tangent p (drift p) ∧
    (drift p).e= -M p*yA p+p.k*(p.β-p.θ)/p.A:=by
  have he:=p.interpolate_e h.pos h.den.ne'
  rw [h.zero,sub_zero] at he
  have hp:=h.pos
  have hd:=h.den
  have hk:=sub_pos.mpr h.hi
  unfold tangent drift g yA ye yj ChamberResponse.b ChamberResponse.diry ChamberResponse.ell M
  dsimp only
  rw [ja h,he]
  unfold Params.f Params.p Params.θ Params.k Params.t
  constructor <;> field_simp <;> ring
theorem west (hA:2≤p.A) (hq:p.q<1/3): (drift p).A<0:=by
  unfold drift yA Params.k
  dsimp only
  rw [sub_neg,div_lt_iff₀ (by linarith only [hA])]
  nlinarith only [hA,hq,mul_nonneg (sub_nonneg.mpr hA) (show 0≤1-p.q by linarith only [hq])]
theorem north (h:Focus.Weak p) (hw:Well p) (hA:2≤p.A):0<(drift p).e:=by
  have hC:=hw.mode.2.1
  have hq:=hw.mode.2.2.1
  have hm:0<M p:=by unfold M;positivity
  have ha:=west hA hw.bound.1.2.1
  have hb:p.θ<p.β:=by
    linarith only [hw.bound.2.2.2,mul_pos h.pos hw.bound.1.2.2.2]
  rw [(controls h).2]
  exact add_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos hm) ha) (div_pos (mul_pos h.kp (sub_pos.mpr hb)) h.pos)
theorem gain (h:Focus.Weak p) (hs:0<score p):0<g p:=by
  rw [ga h]
  exact div_pos (mul_pos (mul_pos (mul_pos h.kp (add_pos one_pos h.pos)) h.beta) hs) h.pos
theorem escapes (h:Focus.Weak p) (hw:Well p) (hs:0<score p):Wire.Inward p (drift p):=by
  intro z hz
  have hp:ChamberCollision.Basic p:=⟨h.pos,hw.mode.2.2.1,h.hi⟩
  have hh:=ChamberResponse.opposite hp hz.1 hz.2 (hz.at_min hw)
  rw [ChamberResponse.w,h.zero,mul_zero,zero_div,zero_mul,add_zero] at hh
  unfold Wire.changeR drift
  dsimp only
  linarith only [hh,mul_pos (gain h hs) hz.1]

theorem correction (p:Params):vector (drift p)=vector (ChamberSingleLoop.Y p)-
    g p • vector eDir-ChamberResponse.b p • vector jDir:=by
  ext <;> simp [vector,drift,ChamberSingleLoop.Y,eDir,jDir]
theorem blows (k:Panel v c) (hk:ChamberSingleLoop.Result c)
    (he:0<ChamberEndpointVariation.outer c eDir) (h:Focus.Weak (decode v)) (hs:0<score (decode v)):
    fderiv ℝ k.gap v (vector (drift (decode v)))<0:=by
  obtain ⟨_,_,hj,_,_,_,hy⟩:=hk
  rw [ChamberResponse.w,h.zero,mul_zero,zero_div,zero_mul,add_zero,ChamberTimeIntegral.slope,div_eq_iff hj.ne'] at hy
  rw [correction,map_sub,map_sub,map_smul,map_smul,k.measure,k.measure,k.measure,hy]
  simp only [smul_eq_mul]
  linarith only [mul_pos (gain h hs) he]

theorem loop (h:Bed f u) (hv:v∈shell f u) (he:circuit (F v)) (hz:(decode v).α=0)
    (hs:0<score (decode v)):∃ c:Knot v,∃ k:Panel v c,fderiv ℝ k.gap v (vector (drift (decode v)))<0:=by
  have hw:=h.well hv
  obtain ⟨a,ha⟩:=peak hw (h.excess hv)
  obtain ⟨m,hm,hh⟩:=hw.curl he
  obtain ⟨z⟩:=hm.curve hw hh
  obtain ⟨c,_,hc,_,hk,hj⟩:=ChamberSingleLoop.general (h.general hv) z
  obtain ⟨k⟩:=Wire.make hm hw hc hk.2.1
  exact ⟨_,k,blows k hk (hj hz) (focus ha hz).2 hs⟩
end Chambers.Sct.Jump.Fade
