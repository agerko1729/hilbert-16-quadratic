import WakeFar261
import WakeCompact261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Wake
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {w:Site→Plane} {x y z:ℝ} {c:Knot v}

open Inlet (Sheet)
variable {a:Sheet} {p:Params}

open Keel (valueS Follows tilt)
def Day (f:Coeff) (v:Site):=Shore v ∧ See f v ∧ 0<valueS v
def Reached (f:Coeff):=∃ v,Day f v ∧ clear (decode v)
theorem advanced (h:Water v) (ho:One f) (he:See f v) (hs:0<valueS v) (ha:2≤v.2.1):
    ∃u,u.1=v.1 ∧ v.2.1<u.2.1 ∧ Day f u:=by
  let d:= -left v
  have hh:0<d.2.1:=neg_pos.mpr (Fade.west (p:=decode v) ha h.high.bound.1.2.1)
  have hp: d.1=0:=by simp [d,left,vector]
  obtain ⟨t,ht,⟨hi,hj⟩,hs⟩:=((show ∀ᶠt in 𝓝[>] (0:ℝ),0<t from eventually_mem_nhdsWithin).and
    ((right h ho he hs ha).and ((proceed h d).eventually ((Keel.smooth_score h.high).continuousAt.eventually_const_lt hs)))).exists
  refine ⟨paddle d (v,t),by rw [step₁,hp,smul_zero,add_zero],?_,hi,hj,hs⟩
  rw [step₂];exact lt_add_of_pos_right _ (mul_pos ht hh)
theorem nightfall (k:Peak v w) (ho:One f) (he:∃ᶠ z in 𝓝 v,Day f z):Follows w v 0:=by
  by_contra hn
  have hu:∀ᶠ z in 𝓝 v,¬Follows w z 0:=by
    have hc:ContinuousAt (fun u:Site=>((0:ℝ),u)) v:=by fun_prop
    exact (hc.eventually (eventually_eventually_nhds.mpr (not_frequently.mp hn))).mono fun _ h hf=>hf h
  obtain ⟨u,⟨hu',hh,hs⟩,hk,hq⟩:=(he.and_eventually ((environment k).and hu)).exists
  have hz:=hu'.weak
  exact hq (follows (hk hz.ge) hz (positive (hk hz.ge) hz hs) ho hh)
theorem light (h:Water v) (ho:One f) (he:∃ᶠ z in 𝓝 v,Day f z) (ha:Fade.start v.1.1<v.2.1):0<valueS v:=by
  have hg:0≤valueS v:=carry (he.mono fun _ h=>h.2.2.le) continuousAt_const (Keel.smooth_score h.high).continuousAt
  apply hg.lt_of_ne
  intro hc
  obtain ⟨w,k⟩:=h.peak
  have hr:=nightfall k ho he
  have hq:Fade.Quint v:=⟨h.weak,hc.symm,(Fade.star h.high.mode.1 k.q).mpr ha⟩
  obtain ⟨r,hr₀,h₀⟩:=tiny k h.weak
  obtain ⟨s,hs,hi⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 r from Ioo_mem_nhdsGT hr₀).and (inward k hq)).exists
  exact hi.not_gt (hr.pos (.inl ⟨rfl,h.weak⟩) k hs.1 (fun _ hu=>h₀.self_of_nhds _ ⟨hu.1,hu.2.trans hs.2.le⟩) hi.ne)
structure Dawn (f:Coeff) (v:Site):Prop where
  water:Water v
  see:See f v
  score:0<valueS v
  high:2<v.2.1
theorem time (hh:Day f u) (ho:One f) (hn:¬Reached f) (ht:Fade.start u.1.1<u.2.1)
    (he:∃ᶠ z in 𝓝 v,z.1=u.1 ∧ u.2.1≤z.2.1 ∧ Day f z):v.1=u.1 ∧ u.2.1≤v.2.1 ∧ Dawn f v:=by
  have hp:v.1=u.1:=by
    by_contra hn
    obtain ⟨_,hs,hv⟩:=(he.and_eventually (continuousAt_fst.eventually_ne hn)).exists
    exact hv hs.1
  have hs:u.2.1≤v.2.1:=carry (he.mono fun _ h=>h.2.1) continuousAt_const continuousAt_snd.fst
  have ha:Fade.start v.1.1<v.2.1:=by rw [hp];exact ht.trans_le hs
  have hu:=hh.1.high
  have hq:0<v.1.1:=by rw [hp];exact hu.mode.2.2.1
  have hi:v.1.1<1/3:=by rw [hp];exact hu.bound.1.2.1
  have hc:0<v.1.2:=by rw [hp];exact hu.mode.2.1
  have hk:2<v.2.1:=(Fade.above hq hi).trans ha
  have hg:=he.mono fun _ h=>h.2.2
  have h:Water v:=converge (hg.mono fun _ hh=>⟨hh.1.toWater,broad_deep hh.1.toWater (fun hx=>hn ⟨_,hh,hx⟩)⟩)
    hq hi hc (by linarith only [hi,hk])
  exact ⟨hp,hs,h,see_limit (hg.mono fun _ h=>h.2.1),light h ho hg ha,hk⟩
end Chambers.Sct.Jump.Shoal.Wake
