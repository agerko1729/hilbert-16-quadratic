import StrandWeakDrift261

/-! Strict first variations of an analytic motion
    produce a uniform path out of simultaneous
    collisions. -/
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
structure Move (v:Site) (go:Site×ℝ→Site):Prop where
  reg:AnalyticAt ℝ go (v,0)
  begin:∀ᶠ w in 𝓝 v,go (w,0)=w

variable {go:Site×ℝ→Site} {y:ℝ}
def Active (v:Site) (go:Site×ℝ→Site):=∀ y:ℝ,y<0 → (decode v).R y=0 → 0<deriv (fun t=>(decode (go (v,t))).R y) 0
namespace Move
variable (k:Move v go)
include k
theorem home:go (v,0)=v:=k.begin.self_of_nhds
theorem start:Tendsto go (𝓝 (v,0)) (𝓝 v):=by simpa only [k.home] using k.reg.continuousAt.tendsto
theorem lower {H:Site→ℝ} (h:AnalyticAt ℝ H v) (hd:deriv (fun t=>H (go (v,t))) 0<0):
    ∀ᶠ z:Site×ℝ in 𝓝 (v,0),0<z.2 → H (go z)<H z.1:=by
  have ha:AnalyticAt ℝ (fun z=> -H (go z)) (v,0):=by
    have h':AnalyticAt ℝ H (go (v,0)):=by rwa [k.home]
    exact (h'.comp k.reg).neg
  have hh:=gains ha (by simpa using neg_pos.mpr hd)
  filter_upwards [hh,continuousAt_fst.eventually k.begin] with z hi he ht
  have h:=hi ht;rw [he] at h;exact neg_lt_neg_iff.mp h
theorem swing (hq:0<v.1.1) (hy:y<0) (he:0<deriv (fun t=>(decode (go (v,t))).R y) 0):
    ∀ᶠ z:(Site×ℝ)×ℝ in 𝓝 ((v,0),y),0<z.1.2 → (decode z.1.1).R z.2 < (decode (go z.1)).R z.2:=by
  let W(z:(Site×ℝ)×ℝ):=(z.1.1,z.2)
  let H(z:(Site×ℝ)×ℝ):=(decode (go (W z))).R z.1.2
  have hm:AnalyticAt ℝ W ((v,y),0):=by unfold W;apply ContDiffAt.analyticAt;fun_prop
  have hl:AnalyticAt ℝ (fun z=>(go (W z),z.1.2)) ((v,y),0):=
    (k.reg.comp (f:=W) (x:=((v,y),0)) hm).prod (by apply ContDiffAt.analyticAt;fun_prop)
  have ha:AnalyticAt ℝ (fun z:Site×ℝ=>(decode z.1).R z.2) (go (v,0),y):=by
    rw [k.home];have hn:=hy.ne
    unfold Params.R Params.xNull decode
    apply ContDiffAt.analyticAt;fun_prop (disch:=positivity)
  have hb:AnalyticAt ℝ H ((v,y),0):=ha.comp (f:=fun z=>(go (W z),z.1.2)) (x:=((v,y),0)) hl
  have hc:ContinuousAt (fun z:(Site×ℝ)×ℝ=>((z.1.1,z.2),z.1.2)) ((v,0),y):=by fun_prop
  filter_upwards [hc.eventually (gains hb he),continuousAt_fst.fst.eventually k.begin] with z ht hi hp
  have hh:=ht hp
  change (decode (go (z.1.1,0))).R z.2 < (decode (go z.1)).R z.2 at hh
  rwa [hi] at hh

theorem dry (hi:Active v go) (h:(decode v).indefinite):
    ∀ᶠ z:Site×ℝ in 𝓝 (v,0),Glean z.1 → 0<z.2 → Dry (go z):=by
  have hq:0<v.1.1:=h.2.2.1
  have ht:=k.start
  have hf:= (works hq).tendsto.comp ht
  obtain ⟨r,_,hr⟩:=Zeros.uniform_bound (leading_of_good_infinity (infinite_good h))
  have hg : ∀ᶠ z:Site×ℝ in 𝓝 (v,0),∀ m∈Metric.closedBall (0:Plane) r,
      Glean z.1 → 0<z.2 → m.2<0 → vel (F (go z)) m=0 → False:=by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro m _
    have hc : Continuous (fun z:Coeff×Plane=>vel z.1 z.2):=by unfold vel hom;fun_prop
    by_cases he : vel (F v) m=0
    swap
    · have hm : Tendsto (fun z:(Site×ℝ)×Plane=>(F (go z.1),z.2)) (𝓝 ((v,0),m)) (𝓝 (F v,m)):=
        (hf.comp continuousAt_fst.tendsto).prodMk_nhds continuousAt_snd.tendsto
      filter_upwards [hm.eventually (hc.continuousAt.eventually_ne he)] with z hz _ _ _ hh
      exact hz hh
    rcases lt_or_gt_of_ne (height h _ he) with hy|hy
    swap
    · filter_upwards [continuousAt_snd.snd.eventually_const_lt hy] with z hz _ _ hh
      exact (hz.not_gt hh).elim
    have hp : ContinuousAt (fun z:(Site×ℝ)×Plane=>(z.1,z.2.2)) ((v,0),m):=by fun_prop
    have hr:=hi m.2 hy (null h he).2
    filter_upwards [hp.eventually (k.swing hq hy hr),continuousAt_fst.eventually (ht.eventually (range_near h))]
      with z hz hh ha hb hy he
    exact ((ha _ hy).trans_lt (hz hb)).ne' (null hh he).2
  change ∀ᶠ z:Site×ℝ in 𝓝 (v,0),Glean z.1 → 0<z.2 → Dry (go z)
  filter_upwards [hg,hf.eventually hr] with z hg hr ha hb y hy he
  let p:=decode (go z)
  have hh : vel (F (go z)) (p.xNull y,y)=0:=by
    change vel (Bautin.model p) _=0
    change p.R y=0 at he
    rw [←Ascend.evalu,p.field_nullcline hy.ne,he];rfl
  exact hg _ (hr hh) ha hb hy hh


end Move
end Chambers.Sct.Jump.Fade