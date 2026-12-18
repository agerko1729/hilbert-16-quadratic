import SctJumpSafe261
import SctJumpClose261
import HyperNear261

/-! The regular one-orbit side at a strong
    noncircuit contact is locally unique. It
    reaches larger A at the same leading data. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Jump
variable {a : Site→Plane} {v : Site} {x : ℝ} {f h : Coeff}

theorem Guide.same (g : Guide a v x) (k : Pivot a v x) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),∀ᶠ u in 𝓝 v,F u∈U → (field (F u)).cycles.encard=1 →
      JoinedIn U (F u) (F (g.aim ((x,v),t))) :=by
  let L := F ∘ g.aim
  have hs : ∀ᶠ w in 𝓝 ((x,v),(0:ℝ)),ContinuousAt L w:=by
    have hc:=g.analytic.continuousAt.tendsto
    rw [g.aim_zero] at hc
    filter_upwards [hc.eventually k.frame.stable,g.analytic.eventually_analyticAt] with z hz ha
    exact (works hz.q).comp ha.continuousAt
  obtain ⟨T,hT,he⟩:=Ascend.Motion.duration (hs.and (g.safe k))
  filter_upwards [Ioo_mem_nhdsGT hT] with t ht
  have ht' : t∈Icc 0 T:=⟨ht.1.le,ht.2.le⟩
  have h₀:=he.self_of_nhds t ht'
  have hu:=h₀.2 ht.1 (.inl rfl)
  have hc : ContinuousAt (fun w:Node=>L (w,t)) (x,v):=
    h₀.1.comp (f:=fun w:Node=>(w,t)) (x:=(x,v)) (continuousAt_id.prodMk continuousAt_const)
  have hg:=hc.eventually (Duet.Hyper.near_join hu)
  have hj : ∀ᶠ w : Node in 𝓝 (x,v),Solo a w.2 w.1 → JoinedIn U (F w.2) (L ((x,v),t)):=by
    filter_upwards [hg,he,g.starts] with w hg he hs hw
    let P (s:ℝ):=L (w,s)
    have hb : P 0=F w.2:=by simp only [P,L,comp_apply,Guide.aim,hs]
    have hP : ContinuousOn P (Icc 0 T):=fun s hs=>
      ((he s hs).1.comp (f:=fun s=>(w,s)) (x:=s) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    have hh:=((convex_Icc (0:ℝ) T).isPathConnected ⟨0,le_rfl,hT.le⟩).image' hP
    have hq : P '' Icc 0 T⊆U:=by
      rintro _ ⟨s,hs,rfl⟩
      rcases hs.1.eq_or_lt with he'|hl
      · rw [←he',hb];exact hw.reg
      exact (he s hs).2 hl (.inr hw)
    rw [←hb]
    exact ((hh.joinedIn _ (mem_image_of_mem P ⟨le_rfl,hT.le⟩) _ (mem_image_of_mem P ht')).mono hq).trans hg.symm
  filter_upwards [k.near hj,k.frame.stable] with u h₁ h₂ hU ho
  obtain ⟨y,hy⟩:=h₂.solo hU ho
  exact h₁ _ hy hy
theorem Guide.propagate (g : Guide a v x) (k : Pivot a v x) (hc : Close f v) (ho : (field f).cycles.encard=1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), JoinedIn U f (F (g.aim ((x,v),t))) :=by
  filter_upwards [g.same k] with t ht
  obtain ⟨w,hw,hq⟩:=(hc.and_eventually ht).exists
  exact hw.trans (hq hw.target_mem ((count hw).symm.trans ho))

theorem Frame.side_unique (k : Frame v a) (hp : (decode v).admissible)
    (hf : Close f v) (hh : Close h v) (hc : (field f).cycles.encard=1) (hd : (field h).cycles.encard=1) :
    JoinedIn U f h:=by
  obtain ⟨x,hx⟩:=k.choose hf hc
  obtain ⟨g,_⟩:=hx.guide hp
  obtain ⟨_,hj,hh⟩:=((g.propagate hx hf hc).and (g.propagate hx hh hd)).exists
  exact hj.trans hh.symm

theorem direction_neg (hp : (decode v).admissible) : (decode v).direction.A<0:=by
  let p:=decode v
  have hq:=hp.2.1.2.1
  have hA:=p.A_gt hp
  change -(p.k*p.A-1-p.q)/(1+p.A)<0
  change p.q<1/3 at hq
  unfold FourCycles.Params.k
  apply div_neg_of_neg_of_pos _ (by linarith)
  nlinarith only [hA,hq,mul_pos (by linarith only [hq]:0<1-p.q) (show 0<p.A-2 by linarith)]

theorem Frame.grows (k : Frame v a) (hp : (decode v).admissible) (hf : Close f v)
    (hc : (field f).cycles.encard=1) :
    ∃ᶠ w in 𝓝 v,w.1=v.1 ∧ v.2.1<w.2.1 ∧ JoinedIn U f (F w):=by
  obtain ⟨x,hx⟩:=k.choose hf hc
  obtain ⟨g,hg⟩:=hx.guide hp
  have hs : ContinuousAt (fun s:ℝ=>g.aim ((x,v),s)) 0:=
    g.analytic.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  have ht : Tendsto (fun s:ℝ=>g.aim ((x,v),s)) (𝓝[>] 0) (𝓝 v):=by
    simpa only [g.aim_zero] using hs.tendsto.mono_left nhdsWithin_le_nhds
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin,g.propagate hx hf hc] with t ht hh
  obtain ⟨ha,hb⟩:=hg ((x,v),t)
  exact ⟨ha,by unfold Guide.aim;rw [hb];linarith only [mul_neg_of_pos_of_neg (show 0<t from ht) (direction_neg hp)],hh⟩

def SideReached:= ∀ v a,Frame v a → deep (decode v) → neutral (F v) →
  (∃ f,Close f v ∧ (field f).cycles.encard=1) →
  ∃ f,Close f v ∧ (field f).cycles.encard=1 ∧ Base.negativeAccess (reverse f)
theorem SideReached.singles (hh : SideReached) : SinglesReach:=by
  apply Reaches.singles
  rintro f ho ⟨v,a,hv,hp,hn,he⟩
  have hc : (field (reverse f)).cycles.encard=1:=congrArg Prod.fst ((reverse_sizes f).trans ho)
  obtain ⟨g,hg,hg',P,hP,hd,hk⟩:=hh _ _ hv hp hn ⟨_,he,hc⟩
  have hj:=reverse_joins (hv.side_unique hp.1 he hg hc hg')
  rw [reverse_twice] at hj
  exact ⟨P,hP,hd,Hopf.approaches.prepend hk hj⟩
end Chambers.Sct.Jump
