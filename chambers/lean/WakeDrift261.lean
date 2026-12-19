import WakeAnnul261
import WakeGuard261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Wake
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {w:Site→Plane} {x y z:ℝ} {c:Knot v}

open Inlet (Sheet)
variable {a:Sheet} {p:Params}

open Keel (valueS Clears)
open ChamberTimeIntegral (Column eDir jDir)
def left (v:Site):=vector (Fade.drift (decode v))
theorem left_tangent (h:Water v):Tangent v (left v):=by
  obtain ⟨_,k⟩:=h.peak
  exact tangent h (Fade.controls (focus k h.weak).2).1
theorem right_tangent (h:Water v):Tangent v (-left v):=by
  rw [Tangent,map_neg,left_tangent h,neg_zero]
theorem lowers (h:Water v) (hn:¬Wet v) (hy:y<0) (hz:(decode v).R y=0):
    fderiv ℝ (fun z:Site=>(decode z).R y) v (left v)= -y*Fade.g (decode v):=by
  obtain ⟨_,k⟩:=h.peak
  have hw:=(focus k h.weak).2
  have hr:Wall (decode v) (-y):=⟨neg_pos.mpr hy,by rwa [neg_neg]⟩
  have hp:ChamberCollision.Basic (decode v):=⟨hw.pos,k.q,hw.hi⟩
  have hh:=ChamberResponse.opposite hp hr.1 hr.2 (hr.at_min (h.high.well hn))
  rw [ChamberResponse.w,hw.zero,mul_zero,zero_div,zero_mul,add_zero,neg_neg] at hh
  rw [left,fall h (Fade.controls hw).1 hy]
  unfold changeR Fade.drift
  dsimp only
  linarith only [hh]
theorem right_lift (k:Peak v w) (h:Unit w v x) (hw:(decode v).α=0) (hs:0<valueS v):
    0<pressure w x v (-left v):=by
  have hu:=Gauge.vanish k h hw
  have hv:=tilt_lift k h
  have he:((0,-left v):Node)=Fade.g (decode v) • (0,vector eDir)-(0,vector (Gauge.baseY (decode v))):=by
    ext <;> simp [left,Fade.drift,vector,eDir,Gauge.baseY]
  rw [pressure,he,map_sub,map_smul,smul_eq_mul]
  change 0<Fade.g (decode v)*Reed.lift w v x eDir-Reed.lift w v x _
  rw [hu,sub_zero]
  exact mul_pos (Fade.gain (focus k hw).2 hs) hv
theorem right (h:Water v) (ho:One f) (he:See f v) (hs:0<valueS v) (ha:2≤v.2.1):
    ∀ᶠ t in 𝓝[>] (0:ℝ),Shore (paddle (-left v) (v,t)) ∧ See f (paddle (-left v) (v,t)):=by
  obtain ⟨w,k⟩:=h.peak
  have ht:=right_tangent h
  have hd:Dropping v (-left v):=by
    intro hn y hy hz
    rw [map_neg,lowers h hn hy hz]
    exact neg_neg_of_pos (mul_pos (neg_pos.mpr hy) (Fade.gain (focus k h.weak).2 hs))
  have hi:¬circuit (F v):=by
    apply avoids k h.weak (positive k h.weak hs) ho he
    exact (mul_le_mul_of_nonneg_right (by change 3≤1+v.2.1;linarith only [ha]) h.high.bound.1.2.2.2.le).trans_lt h.excess
  have hv:Shield all f w v (-left v):=guarded k h hs.ne' (fun _ hx=>shut k h ht hs ho hx.1 (right_lift k hx h.weak hs))
  exact (show Course all f w v (-left v) from ⟨ht,hd,.inl hi,hv⟩).advance k h ho he.always
theorem downforce (h:Water v) (hs:negative v):Fade.g (decode v)<0:=by
  obtain ⟨_,k⟩:=h.peak
  have hw:=(focus k h.weak).2
  rw [Fade.ga hw]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (mul_pos hw.kp (add_pos one_pos hw.pos)) hw.beta) hs) hw.pos
theorem heavy (h:Water v) (hs:valueS v≤0):ChamberLoopMass.General (decode v):=by
  have hg:=h.high
  refine ⟨hg.bound.1.1,hg.bound.1.2.1,hg.bound.2.1,hg.mode.2.1,hg.bound.2.2.1,?_,h.excess⟩
  apply lt_trans _ (Gauge.margin h.high.mode h.back hs)
  exact mul_lt_mul_of_pos_right (by nlinarith only [hg.bound.2.1]) hg.bound.1.2.2.2
theorem flow (h:Water v) (p:Board v c) (hk:ChamberSingleLoop.Result c):
    fderiv ℝ p.gap v (left v)= -Fade.g (decode v)*ChamberEndpointVariation.outer c eDir:=by
  obtain ⟨_,_,hj,_,_,_,hy⟩:=hk
  rw [ChamberResponse.w,h.weak,mul_zero,zero_div,zero_mul,add_zero,ChamberTimeIntegral.slope,div_eq_iff hj.ne'] at hy
  rw [left,Fade.correction,map_sub,map_sub,map_smul,map_smul,p.measure,p.measure,p.measure,hy]
  simp only [smul_eq_mul];ring
theorem negative_left (h:Water v) (k:Peak v w) (hs:negative v):Course all f w v (left v):=by
  refine ⟨left_tangent h,?_,?_,dark h hs⟩
  · intro hn y hy hz
    rw [lowers h hn hy hz]
    exact mul_neg_of_pos_of_neg (neg_pos.mpr hy) (downforce h hs)
  by_cases hi:circuit (F v)
  swap;exact .inl hi
  obtain ⟨m,hm,hh⟩:=k.well.curl hi
  obtain ⟨z⟩:=hm.curve k.well hh
  obtain ⟨c,_,hc,_,hk,hj⟩:=ChamberSingleLoop.general (heavy h hs.le) z
  obtain ⟨p⟩:=make hm k.well hc hk.2.1
  refine .inr ⟨_,p,?_,?_⟩
  · change 0<fderiv ℝ p.gap v (vector jDir)
    rw [p.measure];exact hk.2.2.1
  rw [flow h p hk]
  exact mul_pos (neg_pos.mpr (downforce h hs)) (hj h.weak)
end Chambers.Sct.Jump.Shoal.Wake
