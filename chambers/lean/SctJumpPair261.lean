import SctJumpFall261

/-! A contact reached from two orbits has a
    unique regular two-orbit side. That side
    permits arbitrary motion in all but the
    constant affine coefficient. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Jump
open Ascend.Motion
variable {a : Site→Plane} {v d : Site} {x : ℝ} {f h : Coeff}
def shift (d : Site) (u : Node×ℝ):Node:=u.1+u.2 • (0,d)
theorem shifting (d : Site) : ContDiff ℝ ⊤ (shift d):=by unfold shift;fun_prop
@[simp] theorem no_shift (d : Site) (z : Node) : shift d (z,0)=z:=by simp [shift]
theorem shift_eq (d : Site) (u : Node×ℝ) : shift d u=(u.1.1,u.1.2+u.2 • d):=by
  apply Prod.ext <;>simp [shift]

theorem Fall.lift (k : Fall f a v x) (hd : 0<col (D a) (0,d) (x,v)) :
    ∀ᶠ z in 𝓝 ((x,v),(0:ℝ)),0<z.2 → D a z.1<D a (shift d z) :=by
  have hs : AnalyticAt ℝ (shift d) ((x,v),0):=by
    apply ContDiffAt.analyticAt;unfold shift;fun_prop
  have hi:=k.frame.at_hit k.hit
  have he : AnalyticAt ℝ (D a) (shift d ((x,v),0)):=by rw [no_shift];exact hi
  have hh : HasDerivAt (fun t:ℝ=>shift d ((x,v),t)) (0,d) 0:=by
    simpa [shift] using ((hasDerivAt_id' (0:ℝ)).smul_const ((0,d):Node)).const_add (x,v)
  have hc:=hi.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hh (by simp)
  have ht : 0<deriv (fun t=>(D a ∘ shift d) ((x,v),t)) 0:=by
    rw [show deriv (fun t=>(D a ∘ shift d) ((x,v),t)) 0=_ from hc.deriv];exact hd
  simpa only [comp_apply,no_shift] using gains (he.comp hs) ht

def Pushed (f : Coeff) (v d : Site):=∀ᶠ t in 𝓝[>] (0:ℝ),JoinedIn U f (F (v+t • d))
theorem Fall.push (k : Fall f a v x) (hf : Fixed v) (hd : 0<col (D a) (0,d) (x,v)) :
    Pushed f v d:=by
  obtain ⟨l,r,hx,hb⟩:=k.ends
  let L (z : Node×ℝ):=F (shift d z).2
  have hs : Continuous (fun z:Node×ℝ=>(shift d z).2):=(shifting d).continuous.snd
  have hc : Tendsto (fun z:Node×ℝ=>(shift d z).2) (𝓝 ((x,v),0)) (𝓝 v):=by
    simpa using hs.tendsto ((x,v),0)
  have he : ∀ᶠ w in 𝓝 ((x,v),(0:ℝ)),ContinuousAt L w ∧ (0<w.2 → D a w.1=0 → L w∈U):=by
    filter_upwards [hc.eventually hf.near,hc.eventually k.frame.stable,
      hc.eventually (hb.near k.frame (hx.1.trans hx.2).le),continuousAt_fst.fst.eventually_mem (isOpen_Ioo.mem_nhds hx),
      k.lift hd] with w hf hk hb hx he
    refine ⟨(works hk.q).comp (f:=fun z:Node×ℝ=>(shift d z).2) (x:=w) hs.continuousAt,fun ht hz=>?_⟩
    have ha:=he ht
    rw [hz] at ha
    have hh : (shift d w).1∈Ioo l r:=by rw [shift_eq];exact hx
    exact hk.pair_free hf hb.1 hh hb.2.1 ha hb.2.2
  obtain ⟨T,hT,he⟩:=Ascend.Motion.duration he
  filter_upwards [Ioo_mem_nhdsGT hT] with t ht
  have ht' : t∈Icc 0 T:=⟨ht.1.le,ht.2.le⟩
  have h₀:=he.self_of_nhds t ht'
  have hu:=h₀.2 ht.1 (sub_eq_zero.mpr k.hit.fix)
  have hb : ContinuousAt (fun z:Node=>L (z,t)) (x,v):=
    h₀.1.comp (f:=fun z:Node=>(z,t)) (x:=(x,v)) (continuousAt_id.prodMk continuousAt_const)
  obtain ⟨w,⟨hw,hj⟩,hg,he⟩:=(k.some.and_eventually ((hb.eventually (Duet.Hyper.near_join hu)).and he)).exists
  let P (s:ℝ):=L (w,s)
  have hz : P 0=F w.2:=by simp [P,L]
  have hP : ContinuousOn P (Icc 0 T):=fun s hs=>
    ((he s hs).1.comp (f:=fun s=>(w,s)) (x:=s) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hh:=((convex_Icc (0:ℝ) T).isPathConnected ⟨0,le_rfl,hT.le⟩).image' hP
  have hq : P '' Icc 0 T⊆U:=by
    rintro _ ⟨s,hs,rfl⟩
    rcases hs.1.eq_or_lt with hs'|hl
    · rw [←hs',hz];exact hw.reg
    exact (he s hs).2 hl (sub_eq_zero.mpr hw.hit.fix)
  rw [←hz] at hj
  exact hj.trans (((hh.joinedIn _ (mem_image_of_mem P ⟨le_rfl,hT.le⟩) _ (mem_image_of_mem P ht')).mono hq).trans hg.symm)

theorem Frame.join (k : Frame v a) (hc : Close f v) (hu : F v∈U) : JoinedIn U f (F v):=by
  obtain ⟨_,ha,hb⟩:=(hc.and_eventually ((works k.q).eventually (Duet.Hyper.near_join hu))).exists
  exact ha.trans hb.symm
theorem Frame.follow (k : Frame v a) (hc : Close f v) (hu : F v∈U) (d : Site) : Pushed f v d:=by
  have ht : Tendsto (fun t:ℝ=>v+t • d) (𝓝[>] 0) (𝓝 v):=by
    have hh : Continuous (fun t:ℝ=>v+t • d):=by fun_prop
    simpa using (hh.tendsto 0).mono_left nhdsWithin_le_nhds
  exact (ht.eventually ((works k.q).eventually (Duet.Hyper.near_join hu))).mono
    (fun _ h=>(k.join hc hu).trans h)
theorem Frame.rise_pair (k : Frame v a) (hv : Fixed v) (hc : Close f v) (ho : (field f).cycles.encard=2) :
    Pushed f v B.2:=by
  by_cases h:F v∈U
  · exact k.follow hc h _
  obtain ⟨x,hx⟩:=k.arrives hc ho
  have hu:=hx.unit hv h
  exact hx.push hv (k.response (k.need hv hu) hu).1
theorem Frame.side_pair (k : Frame v a) (hv : Fixed v)
    (hf : Close f v) (hh : Close h v) (hc : (field f).cycles.encard=2) (hd : (field h).cycles.encard=2) :
    JoinedIn U f h:=by
  obtain ⟨_,hf,hh⟩:=((k.rise_pair hv hf hc).and (k.rise_pair hv hh hd)).exists
  exact hf.trans hh.symm

theorem Frame.steer_pair (k : Frame v a) (hv : Fixed v) (hc : Close f v)
    (ho : (field f).cycles.encard=2) (d : Site):∃ c:ℝ,Pushed f v (d+c • B.2):=by
  by_cases h:F v∈U
  · exact ⟨0,k.follow hc h _⟩
  obtain ⟨x,hx⟩:=k.arrives hc ho
  have hu:=hx.unit hv h
  have hb:=(k.response (k.need hv hu) hu).1
  let c:=(1-col (D a) (0,d) (x,v))/col (D a) B (x,v)
  refine ⟨c,hx.push hv ?_⟩
  have he : ((0,d+c • B.2):Node)=(0,d)+c • B:=by apply Prod.ext <;>simp [B]
  have hh : c*col (D a) B (x,v)=1-col (D a) (0,d) (x,v):=div_mul_cancel₀ _ hb.ne'
  unfold col at hh ⊢
  rw [he,map_add,map_smul,smul_eq_mul,hh]
  linarith
end Chambers.Sct.Jump
