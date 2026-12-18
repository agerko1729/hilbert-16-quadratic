import SctJumpPeak261

/-! Raising j while slightly lowering A eliminates
    all lower degeneracies. This is uniform in the
    base parameter and in the positive duration. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Jump
open FourCycles Confinement
variable {v : Site}
def Glean (v : Site) := ∀ y,y<0 → 0≤(decode v).R y
def step (δ : ℝ) : Site := (0,-δ,0,1)
private abbrev Travel := ℝ × Site × ℝ
private def go (z : Travel) := z.2.1+z.2.2 • step z.1
private theorem motion : Continuous go:=by unfold go step;fun_prop
private theorem swing (hq : 0<v.1.1) {y : ℝ} (hy : y<0) :
    ∀ᶠ z:Travel×ℝ in 𝓝 ((0,v,0),y),0<z.1.2.2 → (decode z.1.2.1).R z.2 < (decode (go z.1)).R z.2:=by
  let H (w:(ℝ × Site × ℝ)×ℝ):=(decode (go (w.1.1,w.1.2.1,w.2))).R w.1.2.2
  have hz:y≠0:=hy.ne
  have ha : AnalyticAt ℝ H ((0,v,y),0):=by
    apply ContDiffAt.analyticAt
    unfold H go step Params.R Params.xNull decode
    have he: (1+2*v.1.1)*y≠0:=mul_ne_zero (by positivity) hz
    fun_prop (disch:=simpa only [Prod.fst,Prod.snd,zero_smul,add_zero] using he)
  have he : (fun t=>H ((0,v,y),t))=(fun t=>(decode v).R y+t):=by
    ext t;simp [H,go,step,Params.R,Params.xNull,decode,add_assoc]
  have hh : 0<deriv (fun t=>H ((0,v,y),t)) 0:=by rw [he,((hasDerivAt_id' _).const_add _).deriv];norm_num
  have hc : ContinuousAt (fun z:Travel×ℝ=>((z.1.1,z.1.2.1,z.2),z.1.2.2)) ((0,v,0),y):=by fun_prop
  simpa only [H,go,zero_smul,add_zero] using hc.eventually (gains ha hh)

private theorem escape (h : (decode v).indefinite) :
    ∀ᶠ z:Travel in 𝓝 (0,v,0),Glean z.2.1 → 0<z.2.2 → Dry (go z):=by
  have hq : 0<v.1.1:=h.2.2.1
  have ht : Tendsto go (𝓝 (0,v,0)) (𝓝 v):=by simpa [go] using motion.tendsto (0,v,0)
  have hf:= (works hq).tendsto.comp ht
  obtain ⟨r,_,hr⟩:=Zeros.uniform_bound (leading_of_good_infinity (infinite_good h))
  have hg : ∀ᶠ z:Travel in 𝓝 (0,v,0),∀ m∈Metric.closedBall (0:Plane) r,
      Glean z.2.1 → 0<z.2.2 → m.2<0 → vel (F (go z)) m=0 → False:=by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro m _
    have hc : Continuous (fun z:Coeff×Plane=>vel z.1 z.2):=by unfold vel hom;fun_prop
    by_cases he : vel (F v) m=0
    swap
    · have hm : Tendsto (fun z:Travel×Plane=>(F (go z.1),z.2)) (𝓝 ((0,v,0),m)) (𝓝 (F v,m)):=
        (hf.comp continuousAt_fst.tendsto).prodMk_nhds continuousAt_snd.tendsto
      filter_upwards [hm.eventually (hc.continuousAt.eventually_ne he)] with z hz _ _ _ hh
      exact hz hh
    rcases lt_or_gt_of_ne (height h _ he) with hy|hy
    swap
    · filter_upwards [continuousAt_snd.snd.eventually_const_lt hy] with z hz _ _ hh
      exact (hz.not_gt hh).elim
    have hp : ContinuousAt (fun z:Travel×Plane=>(z.1,z.2.2)) ((0,v,0),m):=by fun_prop
    filter_upwards [hp.eventually (swing hq hy),continuousAt_fst.eventually (ht.eventually (range_near h))]
      with z hz hh ha hb hy he
    exact ((ha _ hy).trans_lt (hz hb)).ne' (null hh he).2
  filter_upwards [hg,hf.eventually hr] with z hg hr ha hb y hy he
  let p:=decode (go z)
  have hh : vel (F (go z)) (p.xNull y,y)=0:=by
    change vel (Bautin.model p) _=0
    change p.R y=0 at he
    rw [←Ascend.evalu,p.field_nullcline hy.ne,he];rfl
  exact hg _ (hr hh) ha hb hy hh

theorem escape_near (h : (decode v).indefinite) :
    ∀ᶠ δ in 𝓝 (0:ℝ),∀ᶠ z:Site×ℝ in 𝓝 (v,0),Glean z.1 → 0<z.2 → Dry (z.1+z.2 • step δ):=by
  obtain ⟨s,hs,t,ht,h⟩:=mem_nhds_prod_iff.mp (escape h)
  filter_upwards [hs] with δ hδ
  filter_upwards [ht] with z hz
  exact h (show (δ,z)∈s ×ˢ t from ⟨hδ,hz⟩)
end Chambers.Sct.Jump
