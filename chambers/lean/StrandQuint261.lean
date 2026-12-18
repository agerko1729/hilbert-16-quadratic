import StrandWeakOpen261

/-! Every normalized pair chamber approaches
    an attracting weak focus of order two
    at fixed homogeneous part. -/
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
variable {w:Site} {go:Site×ℝ→Site}

theorem motion (h:Bed f u) (hv:v∈shell f u) (hz:(decode v).α=0) (hs:0<score (decode v)):
    ∀ᶠ z:Site×ℝ in 𝓝 (v,0),ContinuousAt (F ∘ slide (drift (decode v))) z ∧
    (z.1∈room f u → 0<z.2 → Place (slide (drift (decode v)) z) ∧ F (slide (drift (decode v)) z)∈U):=by
  obtain ⟨a,k⟩:=peak (h.well hv) (h.excess hv)
  obtain ⟨x,hx⟩:=h.rain hv k
  obtain ⟨l,r,he⟩:=annulus hx hz hs
  let X:=drift (decode v)
  have hg:=sliding X v
  have hd:=hg.dry (active (focus k hz).2 k.well hs) k.well.mode
  filter_upwards [hg.reg.eventually_analyticAt,hg.start.eventually (range_near k.well.mode),
    hg.start.eventually (environment k),hg.start.eventually he,hd,steps h hv hz hs] with z hc hm hk he hd hg
  refine ⟨(works hm.2.2.1).comp hc.continuousAt,fun hw ht=>?_⟩
  have ha:=h.pressure hw
  have hb:0<(decode (slide X z)).α:=by
    obtain ⟨w,t⟩:=z
    have ha':0<w.2.1:=ha.1.1
    have hb':0<(slide X (w,t)).2.1:=hm.1
    rw [alpha ha.1.2.1.1 ha' hb']
    exact mul_pos ha.1.2.2.1 (by positivity)
  have hh:Dry (slide X z):=hd (fun y hy=>(below hw.2.2.1 ha hy).le) ht
  have hi:=hk hb.le hh
  have hf:=here hi hb hh (hg hw ht hh hi.well)
  exact ⟨hf.place,he.in_U hf (h.fixed.other hw.1)⟩

theorem travel {P:Set Site} (hg:Move v go)
    (hh:∀ᶠ z:Site×ℝ in 𝓝 (v,0),ContinuousAt (F ∘ go) z ∧
      (z.1∈P → 0<z.2 → Place (go z) ∧ F (go z)∈U)):
    ∃ T>0,∀ᶠ w in 𝓝 v,w∈P → F w∈U → ∀ t∈Ioc 0 T,Place (go (w,t)) ∧ JoinedIn U (F w) (F (go (w,t))):=by
  obtain ⟨T,hT,he⟩:=Ascend.Motion.duration hh
  refine ⟨T,hT,?_⟩
  filter_upwards [he,hg.begin] with w he hg hw hu t ht
  let L(s:ℝ):=F (go (w,s))
  have hz:L 0=F w:=by unfold L;rw [hg]
  have hc:ContinuousOn L (Icc 0 T):=fun s hs=>
    ((he s hs).1.comp (f:=fun t:ℝ=>(w,t)) (x:=s) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have h₀:0∈Icc (0:ℝ) T:=⟨le_rfl,hT.le⟩
  have h₁:t∈Icc (0:ℝ) T:=⟨ht.1.le,ht.2⟩
  have hp:=((convex_Icc (0:ℝ) T).isPathConnected ⟨0,h₀⟩).image' hc
  have hs:L '' Icc 0 T⊆U:=by
    rintro _ ⟨s,hs,rfl⟩
    rcases hs.1.eq_or_lt with he'|he'
    · rwa [←he',hz]
    exact ((he s hs).2 hw he').2
  rw [←hz]
  exact ⟨((he t h₁).2 hw ht.1).1,(hp.joinedIn _ (mem_image_of_mem L h₀) _ (mem_image_of_mem L h₁)).mono hs⟩

theorem dies (h:Wire.Floor f u v):score (decode v)=0:=by
  have hb:=h.bed
  have hv:=h.shell'
  have hi:2≤(decode v).A:=(hb.skeleton hv).2.2
  have hz:=h.weak
  obtain ⟨a,k⟩:=peak (hb.well hv) (hb.excess hv)
  let X:=drift (decode v)
  have hx:X.A<0:=west hi k.well.bound.1.2.1
  have he:0<X.e:=north (focus k hz).2 k.well hi
  refine le_antisymm ?_ (limits hb hv).2
  by_contra! hn
  obtain ⟨T,hT,ht⟩:=travel (sliding X v) (motion hb hv hz hn)
  have hl:∀ᶠ w:Site in 𝓝 v,w.2.1+T*X.A<v.2.1:=
    (continuousAt_snd.fst.add continuousAt_const).eventually_lt_const (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hT hx))
  obtain ⟨w,hw,hh,h₀⟩:=((mem_closure_iff_frequently.mp hv).and_eventually (ht.and hl)).exists
  have hj:=hw.2.2.2
  obtain ⟨hp,hg⟩:=hh hw hj.target_mem _ ⟨hT,le_rfl⟩
  have he':slide X (w,T)∈room f u:=⟨hw.1,hw.2.1.trans (le_add_of_nonneg_right (mul_pos hT he).le),hp,hj.trans hg⟩
  exact h₀.not_ge (h.low (subset_closure he'))

theorem endpoint (h:Wire.Floor f u v):Quint v ∧ ∃ a,Rain f u a v 0:=by
  have hb:=h.bed
  have hv:=h.shell'
  have hz:=h.weak
  obtain ⟨a,k⟩:=peak (hb.well hv) (hb.excess hv)
  obtain ⟨x,hx⟩:=hb.rain hv k
  rcases hx.exits with ⟨rfl,_⟩|hd
  · exact ⟨vanishes hx hb hv hz,a,hx⟩
  exact ((rises k hz hd (limits hb hv).2).ne' (dies h)).elim
def Terminal (f:Coeff):=∃ u v,Bed f u ∧ v∈shell f u ∧ Quint v ∧ ∃ a,Rain f u a v 0
theorem pair_quint (h:f∈PairModel):Terminal f:=by
  obtain ⟨u,hu⟩:=model_bed h
  obtain ⟨w,v,hv⟩:=Wire.floor hu
  exact ⟨w,v,hv.bed,hv.shell',endpoint hv⟩
def Together:=∀ f g,Terminal f → Terminal g → JoinedIn U f g
theorem Together.pairs (h:Together):PairsJoin:=fun _ hf _ hg=>h _ _ (pair_quint hf) (pair_quint hg)
end Chambers.Sct.Jump.Fade
