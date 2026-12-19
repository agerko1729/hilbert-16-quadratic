import CrestOperator261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Crest
open FourCycles (Params Loop)
open Ascend.Basin (Area Patch code form)
open Chambers.Affine
variable {p:Params} {s z:Plane} {L:Loop p.field} {M:ℝ}
open Wheel Strand.March
variable {f:Coeff} {x:Plane} {G:Set Plane} {r:ℝ}
open Ascend.Basin.Turn
open FourCycles (Surrounds launch)
open FourCycles.One.Stable (Cross)
open ChamberFlightRadius (euclid diameterPair)
variable {m:Plane} {J:ℝ}
open scoped ContDiff
variable {k:Coeff}
namespace Transfer
variable {U:Plane→ℝ} {α:ℝ}

variable {d:Bend} {P:Plane→ℝ} {u:ℝ}
def score (d:Bend) (p:Params) (m s:Plane) (k:Coeff) (u:ℝ) (x:Plane):=
  wedge (d.effect (central p m) k 0 x) (vec p s (x+m) u)
theorem smooth_score (h:ContDiffAt ℝ 1 d.B x):ContinuousAt (score d p m s k u) x:=by
  let g:=central p m
  have hz:ContinuousAt (fun z=>d.slide g k 0 z) x:=by
    have hc:=d.cont.continuousAt (x:=x)
    unfold Bend.slide act jac vel hom;fun_prop (disch:=assumption)
  have hu:ContinuousAt (fun z=>vel (g+(0:ℝ) • k) z) x:=by unfold vel hom;fun_prop
  have he:ContinuousAt (fun y:Plane=>d.effect g k 0 y) x:=
    hz.add ((h.continuousAt_fderiv (by norm_num)).clm_apply hu)
  have hv:ContinuousAt (fun y:Plane=>vec p s (y+m) u) x:=by unfold vec a b;fun_prop
  exact (he.fst.mul hv.snd).sub (he.snd.mul hv.fst)

theorem level (h:Lifts d (central p m) U x) (ha:high m s x≠0)
    (ht:fee (central p m) k U x=high m s x*P x)
    (hv:vel (central p m) x=high m s x • vec p s (x+m) u):
    score d p m s k u x=P x:=by
  have he:=(h.bill k).trans ht
  rw [hv] at he
  apply mul_left_cancel₀ ha
  rw [←he]
  simp [score,wedge];ring

theorem endpoint (hm:p.field.eval m=0) (hs:p.field.eval s=0) (h:Lifts d (central p m) U x) (hx:x+m=s)
    (hc:ContinuousAt P x) (he:∀ᶠ z in 𝓝 x,fee (central p m) k U z=high m s z*P z):
    score d p m s k u x=P x:=by
  let z:=fun t:ℝ=>(s.1+t*u,s.2-t)-m
  have hb:z 0=x:=by simp only [z,zero_mul,add_zero,sub_zero,←hx];exact add_sub_cancel_right x m
  have hg:Tendsto z (𝓝[>] 0) (𝓝 x):=by
    rw [←hb];exact (show Continuous z by unfold z;fun_prop).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hv:∀ᶠ t:ℝ in 𝓝[>] 0,score d p m s k u (z t)=P (z t):=by
    filter_upwards [self_mem_nhdsWithin,hg.eventually h.near,hg.eventually he] with t ht hu hw
    have he':z t+m=(s.1+t*u,s.2-t):=sub_add_cancel ..
    have hh:high m s (z t)=t:=by rw [high,he'];ring
    change 0<t at ht
    have hj:(z t+m).2<s.2:=by rw [he'];exact sub_lt_self _ ht
    have hk:tan s (z t+m)=u:=by
      rw [tan,he'];simp [ht.ne']
    apply level hu (hh.trans_ne ht.ne') hw
    have hd:=chord hs hj
    rw [hk,←centered hm,add_sub_cancel_right,field_eval] at hd
    exact hd
  have hp:ContinuousAt (score d p m s k u) x:=smooth_score h.1
  exact tendsto_nhds_unique ((hp.tendsto.comp hg).congr' hv) (hc.tendsto.comp hg)

theorem test_of (hm:p.field.eval m=0) (hs:p.field.eval s=0)
    (hl:∀x∈track p m s J, Lifts d (central p m) U x)
    (hp:∀x∈track p m s J, 0<P x ∧ ContinuousAt P x ∧
      ∀ᶠ z in 𝓝 x,fee (central p m) k U z=high m s z*P z):d.Test p m s k J:=by
  intro x hx u ht hw hv
  obtain ⟨hP,hc,he⟩:=hp x hx
  have h:=hl _ hx
  refine ⟨h.1,?_⟩
  change 0<score d p m s k u x
  rcases ht.eq_or_lt with ht|ht
  · have ha:x+m=s:=by
      rw [←ht,zero_mul] at hw
      exact Prod.ext (sub_eq_zero.mp hw) (sub_eq_zero.mp ht.symm).symm
    rwa [endpoint hm hs h ha hc he]
  rwa [level h ht.ne' he.self_of_nhds hv]
end Transfer
end Chambers.Crest