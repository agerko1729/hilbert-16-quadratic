import SctJumpDry261
import SctJumpSpread261

/-! Every pair can decrease A near a strong
    noncircuit contact, even at a simultaneous
    lower collision. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Jump
open Ascend.Motion
variable {a : Site→Plane} {u v d : Site} {x l r : ℝ} {f : Coeff}
theorem Spread.lift (k : Spread f u a v x) (hd : 0<col (D a) (0,d) (x,v)) :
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

def Frees (v d : Site) := ∀ᶠ z:Site×ℝ in 𝓝 (v,0),Glean z.1 → 0<z.2 → Dry (z.1+z.2 • d)
def Opens (a : Site→Plane) (v d : Site) (x l r : ℝ):=
  (∃ t∈Ioo l r,0<D a (t,v)) ∨ 0<col (D a) (0,d) (x,v)
theorem Spread.permits (k : Spread f u a v x) (hf : Fixed v) (hh : x∈Ioo l r) :
    ∀ᶠ δ in 𝓝 (0:ℝ),Opens a v (step δ) x l r:=by
  rcases k.allows hf hh with he|he
  · exact .of_forall fun _=>.inl he
  have hz : ((0,step 0):Node)=B:=by simp [step,B]
  have hc : Continuous (fun δ:ℝ=>col (D a) (0,step δ) (x,v)):=by unfold col step;fun_prop
  exact (hc.continuousAt.eventually_const_lt (show 0<col (D a) (0,step 0) (x,v) by rwa [hz])).mono fun _ hz=>.inr hz

theorem Spread.upper (k : Spread f u a v x) (hx : x∈Ioo l r) (hb : Burst a v l r)
    (hd : Opens a v d x l r) :
    ∀ᶠ w:Node×ℝ in 𝓝 ((x,v),0),0<w.2 → D a w.1=0 → ∃ s∈Ioo l r,0<D a (s,(shift d w).2):=by
  rcases hd with ⟨t,ht,hp⟩|he
  · have hs : Tendsto (fun z:Node×ℝ=>(t,(shift d z).2)) (𝓝 ((x,v),0)) (𝓝 (t,v)):=by
      have hh : Continuous (fun z:Node×ℝ=>(t,(shift d z).2)):=continuous_const.prodMk (shifting d).continuous.snd
      simpa using hh.tendsto ((x,v),0)
    exact (hs.eventually ((k.frame.at_ray (hb.1 _ (Ioo_subset_Icc_self ht))).1.continuousAt.eventually_const_lt hp)).mono
      fun _ hs _ _=>⟨t,ht,hs⟩
  filter_upwards [continuousAt_fst.fst.eventually_mem (isOpen_Ioo.mem_nhds hx),k.lift he] with w hw hh ht hz
  exact ⟨(shift d w).1,by rw [shift_eq];exact hw,hz ▸ hh ht⟩

structure SidePush (f:Coeff) (u:Site) (a:Site→Plane) (v:Site) (x:ℝ) (S:Set Site) (d:Site) : Prop where
  base : v∈S
  some : ∃ᶠ w:Node in 𝓝 (x,v),(Outer a w.2 w.1 ∧ w.2∈room f u) ∧ w.2∈S
  skip : ∀ᶠ z:Site×ℝ in 𝓝 (v,0),z.1∈S → 0<z.2 → Dry (z.1+z.2 • d) → ¬circuit (F (z.1+z.2 • d))

theorem Spread.route {S:Set Site} (k : Spread f u a v x) (h : Bed f u) (hv : v∈shell f u)
    (hh : SidePush f u a v x S d)
    (hx : x∈Ioo l r) (hb : Burst a v l r) (hd : Opens a v d x l r) (he : Frees v d) :
    Pushed f v d:=by
  have hf:=h.fixed.other (h.skeleton hv).1
  have hgl:Glean v:=k.frame.well.opposite
  let L (z : Node×ℝ):=F (shift d z).2
  have hs : Continuous (fun z:Node×ℝ=>(shift d z).2):=(shifting d).continuous.snd
  have ht : Tendsto (fun z:Node×ℝ=>(shift d z).2) (𝓝 ((x,v),0)) (𝓝 v):=by
    simpa using hs.tendsto ((x,v),0)
  have ha : ContinuousAt (fun z:Node×ℝ=>(z.1.2,z.2)) ((x,v),0):=by fun_prop
  have he : ∀ᶠ w in 𝓝 ((x,v),(0:ℝ)),ContinuousAt L w ∧ (w.1.2∈S → Glean w.1.2 → 0<w.2 → D a w.1=0 → L w∈U):=by
    filter_upwards [ht.eventually hf.near,ht.eventually (k.frame.regular_near k.strong),
      ht.eventually (range_near k.frame.well.mode),ht.eventually (hb.above k.frame (hx.1.trans hx.2).le),
      ha.eventually he,ha.eventually hh.skip,k.upper hx hb hd] with w hf hk hp hb he hc hh
    refine ⟨(works hp.2.2.1).comp (f:=fun z:Node×ℝ=>(shift d z).2) (x:=w) hs.continuousAt,fun hf' hg ht hz=>?_⟩
    have he' : Dry (shift d w).2:=by rw [shift_eq];exact he hg ht
    obtain ⟨s,hs,hp⟩:=hh ht hz
    have hc' : ¬circuit (F (shift d w).2):=by rw [shift_eq];exact hc hf' ht (he hg ht)
    exact (hk he' hc').pair_free hf hb.1 hs hb.2.1 hp hb.2.2
  obtain ⟨T,hT,he⟩:=Ascend.Motion.duration he
  filter_upwards [Ioo_mem_nhdsGT hT] with t ht
  have ht' : t∈Icc 0 T:=⟨ht.1.le,ht.2.le⟩
  have h₀:=he.self_of_nhds t ht'
  have hu:=h₀.2 hh.base hgl ht.1 (sub_eq_zero.mpr k.hit.fix)
  have hb : ContinuousAt (fun z:Node=>L (z,t)) (x,v):=
    h₀.1.comp (f:=fun z:Node=>(z,t)) (x:=(x,v)) (continuousAt_id.prodMk continuousAt_const)
  obtain ⟨w,⟨⟨hw,hp⟩,hh'⟩,hg,he⟩:=(hh.some.and_eventually ((hb.eventually (Duet.Hyper.near_join hu)).and he)).exists
  have hj:=hp.2.2.2
  have hp' : Glean w.2:=fun _ hy=>(below hp.2.2.1 (h.pressure hp) hy).le
  let P (s:ℝ):=L (w,s)
  have hz : P 0=F w.2:=by simp [P,L]
  have hP : ContinuousOn P (Icc 0 T):=fun s hs=>
    ((he s hs).1.comp (f:=fun s=>(w,s)) (x:=s) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hh:=((convex_Icc (0:ℝ) T).isPathConnected ⟨0,le_rfl,hT.le⟩).image' hP
  have hq : P '' Icc 0 T⊆U:=by
    rintro _ ⟨s,hs,rfl⟩
    rcases hs.1.eq_or_lt with hs'|hl
    · rw [←hs',hz];exact hw.reg
    exact (he s hs).2 hh' hp' hl (sub_eq_zero.mpr hw.hit.fix)
  rw [←hz] at hj
  exact hj.trans (((hh.joinedIn _ (mem_image_of_mem P ⟨le_rfl,hT.le⟩) _ (mem_image_of_mem P ht')).mono hq).trans hg.symm)

theorem Spread.push (k : Spread f u a v x) (h : Bed f u) (hv : v∈shell f u) (hc : ¬circuit (F v))
    (hx : x∈Ioo l r) (hb : Burst a v l r) (hd : Opens a v d x l r) (he : Frees v d) :
    Pushed f v d:=by
  have hf : Tendsto (fun z:Site×ℝ=>z.1+z.2 • d) (𝓝 (v,0)) (𝓝 v):=by
    have hh : Continuous (fun z:Site×ℝ=>z.1+z.2 • d):=by fun_prop
    simpa using hh.tendsto (v,0)
  apply k.route (S:=univ) h hv _ hx hb hd he
  exact ⟨mem_univ _,k.some.mono (fun _ hh=>⟨hh,mem_univ _⟩),
    (hf.eventually (k.frame.well.no_circuit hc)).mono fun _ hg _ _=>hg⟩

end Chambers.Sct.Jump
