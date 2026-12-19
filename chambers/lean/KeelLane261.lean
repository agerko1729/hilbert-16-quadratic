import KeelTurn261
import CorkNet261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Keel
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}

open ChamberKeel (dir Z)
open Inlet.Basin (leave mild)
def weight (v:Site):=Z (decode v)
def lane (v:Site) (t:ℝ):Site:=(v.1,v.2.1,v.2.2.1+t,v.2.2.2+t*weight v)
@[simp] theorem begin (v:Site):lane v 0=v:=by simp [lane]
theorem add (v:Site) (s t:ℝ):lane (lane v s) t=lane v (s+t):=by simp [lane,weight,Z,decode,add_assoc,add_mul]
theorem analytic (v:Site) (t:ℝ):AnalyticAt ℝ (lane v) t:=by unfold lane;apply ContDiffAt.analyticAt;fun_prop
theorem derivative (v:Site) (t:ℝ):HasDerivAt (lane v) (vector (dir (decode v))) t:=by
  have hh:HasDerivAt (fun t:ℝ=>v.2.2.2+t*weight v) (weight v) t:=by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (weight v)).const_add v.2.2.2
  exact (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (((hasDerivAt_id' t).const_add _).prodMk hh))
theorem value (v:Site) (t y:ℝ):(decode (lane v t)).R y=(decode v).R y+t*(y+weight v):=by simp only [lane,decode,Params.R,Params.xNull];ring
def edge (v:Site):= -(decode v).R (decode v).A/((decode v).A+weight v)
def rate (v:Site):=((decode v).A+weight v)/(1+(decode v).A)
def fee (v:Site):=(1-weight v)/(1+(decode v).A)
theorem plus (h:High (decode v)):0<weight v ∧ weight v<1:=by
  have hq:=h.mode.2.2.1
  unfold weight Z;constructor
  · positivity
  exact (div_lt_one (by positivity)).mpr (by linarith only [hq])
theorem paid (h:High (decode v)):0<fee v:=div_pos (sub_pos.mpr (plus h).2) (add_pos one_pos h.mode.1)
theorem rated (h:High (decode v)):0<rate v:=div_pos (add_pos h.mode.1 (plus h).1) (add_pos one_pos h.mode.1)
theorem balance (h:High (decode v)):(decode v).A*fee v<rate v:=by
  have ha:=h.mode.1
  have hp:=(plus h).1
  unfold rate fee;rw [←mul_div_assoc,div_lt_div_iff_of_pos_right (add_pos one_pos ha)]
  linarith only [hp,mul_pos hp ha]
theorem opposite (h:High (decode v)) (hw:Wet v) (hs:2≤v.2.1) (hl:leave (decode v)) (hm:mild (decode v)):
    ∃ y,Z (decode v)≤y ∧ (decode v).R (-y)=0:=by
  obtain ⟨y,hy,he⟩:=beyond h hw hs hl hm
  have hp:0<y:=(plus h).1.trans hy
  have hz: -1< -y:=lt_of_not_ge fun he' =>he.not_gt (h.low he')
  have hc:ContinuousOn (decode v).R (Icc (-1) (-y)):=fun _ hh=>
    (slope_deriv _ (hh.2.trans_lt (neg_neg_of_pos hp)).ne).continuousAt.continuousWithinAt
  obtain ⟨x,hx,he⟩:=intermediate_value_Icc' hz.le hc ⟨he.le,(h.low le_rfl).le⟩
  exact ⟨-x,by linarith only [hy,hx.2],by rwa [neg_neg]⟩
theorem changes (v:Site) (t:ℝ):(decode (lane v t)).α=(decode v).α-t*rate v ∧
    (decode (lane v t)).β=(decode v).β-t*fee v:=by
  unfold Params.α Params.β rate fee
  rw [show (decode (lane v t)).A=(decode v).A from rfl,value,value]
  constructor <;>ring
theorem size (h:High (decode v)):edge v*rate v=(decode v).α:=by
  have ha:=h.mode.1
  have hp:=(plus h).1
  unfold edge rate Params.α
  field_simp

end Chambers.Sct.Jump.Shoal.Keel
