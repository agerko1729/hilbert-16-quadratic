import WakeDrift261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Wake
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {w:Site→Plane} {x y z:ℝ} {c:Knot v}

open Inlet (Sheet)
variable {a:Sheet} {p:Params}

open Keel (valueS tilt)
variable {d:Site} {P:Site→Prop}
theorem across (k:Frame v w) (hx:Unit w v x):v.2.1<Reed.cutoff v.1:=by
  obtain ⟨G,_,hr⟩:=hx.1.ray.orbit k.eval hx.1.fix
  have hn:=hx.2
  rw [dr_eq (k.toPeak.at_hit hx.1).differentiableAt,delta_eq hx.1.ray k.eval,sub_eq_zero] at hn
  have hG:=upper_orbit hr.periodic (k.toPeak.surrounds G hr.periodic) k.eval k.height
  obtain ⟨z,hz,he⟩:=k.wet
  have h₁:0< -z:=neg_pos.mpr hz
  have h₂: -z<1:=by
    have hh: -1<z:=lt_of_not_ge fun hh=>he.not_gt (k.well.low hh)
    linarith only [hh]
  have h₃:(decode v).R (- -z)≤0:=by rw [neg_neg];exact he.le
  have ht:0<(decode v).θ:=k.well.bound.1.2.2.2
  have hb:0<(decode v).β:=(mul_pos (add_pos one_pos k.well.mode.1) ht).trans k.excess
  exact ChamberSplitBound.physical k.toPeak.q k.well.bound.1.2.1 k.well.mode.1 k.strong hb ht le_rfl h₁ h₂ h₃ hG hr hn.le
theorem cutoff_at (h:Water v):ContinuousAt (fun u:Site=>Reed.cutoff u.1) v:=by
  have hq:0<v.1.1:=h.high.mode.2.2.1
  have hk:0<1-v.1.1:=sub_pos.mpr h.high.mode.2.2.2
  have hc:0<v.1.2:=h.high.mode.2.1
  unfold Reed.cutoff Reed.theta ChamberSplitBound.cutoff ChamberSplitBound.M ChamberCoercive.C ChamberCoercive.c ChamberCoercive.m ChamberCoercive.U ChamberCoercive.k
  have h₄:ContinuousAt (fun u:Site=>(4:ℝ)^(1-u.1.1)⁻¹) v:=by
    apply ContinuousAt.rpow
    · fun_prop
    · fun_prop (disch:=positivity)
    left;norm_num
  apply ContinuousAt.rpow
  · fun_prop (disch:=positivity)
  · fun_prop (disch:=positivity)
  left;positivity
theorem far (h:Water v) (ha:Reed.cutoff v.1<v.2.1):Shield P f w v d:=by
  filter_upwards [(move h d).start.eventually ((cutoff_at h).eventually_lt continuousAt_snd.fst ha)] with z hz _ _ _ hk
  by_contra hn
  obtain ⟨_,hs⟩:=hk.danger hn
  exact hz.not_gt (across hk hs)
def up (v:Site):=Keel.tangent v
theorem ascension (h:Water v):Tangent v (up v) ∧ Dropping v (up v):=by
  let X:ChamberTimeIntegral.Column:=⟨0,1,-v.2.1⟩
  have hv:up v=vector X:=rfl
  have hk:Fade.tangent (decode v) X:=by simp [Fade.tangent,X,decode]
  rw [hv]
  refine ⟨tangent h hk,?_⟩
  intro _ y hy _
  rw [fall h hk hy]
  have ha:0<v.2.1:=h.high.mode.1
  unfold changeR X;dsimp only;linarith only [hy,ha]
theorem rising_eq (v:Site) (t:ℝ):paddle (up v) (v,t)=tilt v t:=by
  have hc:Keel.line (up v) (v,t)=tilt v t:=by ext <;>simp [up,Keel.tangent,Keel.line,tilt];ring
  have he:Keel.marginA (tilt v t)=Keel.marginA v:=by
    change (decode (tilt v t)).R v.2.1=_
    rw [Keel.tilt_R,sub_self,zero_mul,add_zero];rfl
  simp only [paddle,hc,he,sub_self,zero_smul,add_zero]
theorem steeper (h:Water v) (ht:0<x) (hu:Water (tilt v x)):valueS v<valueS (tilt v x):=by
  have he:(decode (tilt v x)).β<(decode v).β:=by
    rw [Params.β,Params.β,Keel.tilt_R]
    apply div_lt_div_of_pos_right _ (add_pos one_pos h.high.mode.1)
    exact add_lt_of_neg_right _ (mul_neg_of_neg_of_pos (by linarith only [show 0<v.2.1 from h.high.mode.1]) ht)
  exact sub_lt_sub_right (div_lt_div_of_pos_left h.high.bound.1.2.2.2 hu.back he) _
theorem climb (h:Water v) (he:See f v) (ho:One f) (hc:¬circuit (F v))
    (ha:v.2.1<Fade.start v.1.1 ∨ Reed.cutoff v.1<v.2.1):
    ∃ t>0,Shore (tilt v t) ∧ See f (tilt v t) ∧ valueS v<valueS (tilt v t):=by
  obtain ⟨w,k⟩:=h.peak
  have hd:=ascension h
  have hn:Course all f w v (up v):=⟨hd.1,hd.2,.inl hc,ha.elim (shallow h) (far h)⟩
  obtain ⟨t,ht,hs,hg⟩:=((show ∀ᶠt in 𝓝[>] (0:ℝ),0<t from eventually_mem_nhdsWithin).and (hn.advance k h ho he.always)).exists
  rw [rising_eq] at hs hg
  exact ⟨t,ht,hs,hg,steeper h ht hs.toWater⟩
end Chambers.Sct.Jump.Shoal.Wake
