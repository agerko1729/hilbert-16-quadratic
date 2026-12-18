import ShoalShrink261

/-! Tangential motion preserving zero trace. The correcting
    pressure on both the loop and the opposite minimum is
    the same strictly negative constant. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
variable {p:Params}
open ChamberTimeIntegral (Column jDir eDir)
open ChamberResponse (yA ye yj)
open Fade (gain score tangent M slide)

def drift (p:Params):Column:=⟨yA p,ye p,yj p-(ChamberResponse.b p+p.A*Fade.g p)⟩
theorem controls (h:Focus.Weak p):tangent p (drift p):=by
  have hp:=(Fade.controls h).1
  unfold tangent Fade.drift at hp
  unfold tangent drift
  dsimp only at *
  linarith only [hp]

theorem west (hA:2≤p.A) (hq:p.q<1/3): (drift p).A<0:=by
  unfold drift yA Params.k
  dsimp only
  rw [sub_neg,div_lt_iff₀ (by linarith only [hA])]
  nlinarith only [hA,hq,mul_nonneg (sub_nonneg.mpr hA) (show 0≤1-p.q by linarith only [hq])]
theorem north₀ (h:Focus.Weak p) (hw:High p) (hA:2≤p.A):0<(Fade.drift p).e:=by
  have hC:=hw.mode.2.1
  have hq:=hw.mode.2.2.1
  have hm:0<M p:=by unfold M;positivity
  have ha:=west hA hw.bound.1.2.1
  have hb:p.θ<p.β:=by
    linarith only [hw.bound.2.2.2,mul_pos h.pos hw.bound.1.2.2.2]
  rw [(Fade.controls h).2]
  exact add_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos hm) ha) (div_pos (mul_pos h.kp (sub_pos.mpr hb)) h.pos)

theorem north (h:Focus.Weak p) (hw:High p) (hA:2≤p.A) (hs:0<Fade.score p):0<(drift p).e:=by
  have he:=north₀ h hw hA
  change 0<ye p-Fade.g p at he
  change 0<ye p
  linarith only [he,Fade.gain h hs]
theorem escapes (h:Focus.Weak p) (hw:Well p) (hs:0<Fade.score p):∀z,Wall p z → changeR p (drift p) (-z)<0:=by
  intro z hz
  have hp:ChamberCollision.Basic p:=⟨h.pos,hw.mode.2.2.1,h.hi⟩
  have hh:=ChamberResponse.opposite hp hz.1 hz.2 (hz.at_min hw)
  rw [ChamberResponse.w,h.zero,mul_zero,zero_div,zero_mul,add_zero] at hh
  unfold Wire.changeR drift
  dsimp only
  linarith only [hh,mul_pos h.pos (Fade.gain h hs)]

theorem correction (p:Params):vector (drift p)=vector (ChamberSingleLoop.Y p)-
    (ChamberResponse.b p+p.A*Fade.g p) • vector jDir:=by
  ext <;> simp [vector,drift,ChamberSingleLoop.Y,jDir]
theorem blows (k:Board v c) (hk:ChamberSingleLoop.Result c)
    (h:Focus.Weak (decode v)) (hs:0<Fade.score (decode v)):
    fderiv ℝ k.gap v (vector (drift (decode v)))<0:=by
  obtain ⟨_,_,hj,_,_,_,hy⟩:=hk
  rw [ChamberResponse.w,h.zero,mul_zero,zero_div,zero_mul,add_zero,ChamberTimeIntegral.slope,div_eq_iff hj.ne'] at hy
  rw [correction,map_sub,map_smul,k.measure,k.measure,hy]
  simp only [smul_eq_mul]
  linarith only [mul_pos (mul_pos h.pos (Fade.gain h hs)) hj]

theorem loop (h:Bed f u) (hv:v∈shell f u) (he:circuit (F v)) (hz:(decode v).α=0)
    (hs:0<Fade.score (decode v)):∃ c:Knot v,∃ k:Board v c,fderiv ℝ k.gap v (vector (drift (decode v)))<0:=by
  have hw:=h.well hv
  obtain ⟨a,ha⟩:=peak hw (h.excess hv)
  obtain ⟨m,hm,hh⟩:=hw.curl he
  obtain ⟨z⟩:=hm.curve hw hh
  obtain ⟨c,_,hc,_,hk,hj⟩:=ChamberSingleLoop.general (h.general hv) z
  obtain ⟨k⟩:=make hm hw hc hk.2.1
  exact ⟨_,k,blows k hk (focus ha hz).2 hs⟩

theorem active (h:Focus.Weak (decode v)) (hw:High (decode v)) (hs:0<Fade.score (decode v)):
    Falling v (Fade.slide (drift (decode v))):=by
  intro hn y hy he
  rw [(Fade.rate hy.ne (controls h)).deriv]
  simpa only [neg_neg] using escapes h (hw.well hn) hs (-y) ⟨neg_pos.mpr hy,by rwa [neg_neg]⟩
end Chambers.Sct.Jump.Shoal
