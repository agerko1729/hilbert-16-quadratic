import ZephyrSpireRad261
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.Dune.Zephyr.Tidepool
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F:E×ℝ→ℝ}
  {w d: E} {x y r s t a b c:ℝ} {f:ℝ→ℝ}
namespace Spire
abbrev Key (E:Type*):=E×ℝ×E×ℝ×ℝ
def span (r y:ℝ):=Icc (min r y) (max r y)
lemma enter : r∈span r y:=⟨min_le_left ..,le_max_left ..⟩
lemma leave : y∈span r y:=⟨min_le_right ..,le_max_right ..⟩
lemma middle : Icc r y ⊆span r y:=Icc_subset_Icc (min_le_left ..) (le_max_right ..)
def holds (Q:(E×ℝ)×E→Prop) (z:Key E):=∀s∈Icc 0 z.2.2.2.1,∀v∈span z.2.1 z.2.2.2.2,Q ((z.1+s • z.2.2.1,v),z.2.2.1)
lemma universal {Q:(E×ℝ)×E→Prop} (h:∀ᶠp in 𝓝 ((w,x),d),Q p):
    ∀ᶠz in 𝓝 (w,x,d,0,x),holds Q z:=by
  let G:=fun z:(E×E)×ℝ×ℝ=>((z.1.1+z.2.1 • z.1.2,z.2.2),z.1.2)
  have hc:Continuous G:=by unfold G;fun_prop
  have hd:Tendsto G (𝓝 ((w,d),0,x)) (𝓝 ((w,x),d)):=by simpa [G] using hc.tendsto ((w,d),0,x)
  have he:=hd.eventually h
  rw [nhds_prod_eq] at he
  obtain ⟨A,hA,U,hU,he⟩:=eventually_prod_iff.mp he
  rw [nhds_prod_eq] at hU
  obtain ⟨J,hJ,V,hV,hi⟩:=eventually_prod_iff.mp hU
  obtain ⟨a,b,ht,hv⟩:=mem_nhds_iff_exists_Ioo_subset.mp hJ
  obtain ⟨c,e,hx,hs⟩:=mem_nhds_iff_exists_Ioo_subset.mp hV
  have hg:Continuous (fun z:Key E=>(z.1,z.2.2.1)):=by fun_prop
  have ha:Continuous (fun z:Key E=>z.2.1):=by fun_prop
  have hb:Continuous (fun z:Key E=>z.2.2.2.2):=by fun_prop
  have hq:Continuous (fun z:Key E=>z.2.2.2.1):=by fun_prop
  let z:Key E:=(w,x,d,0,x)
  filter_upwards [(hg.tendsto z).eventually hA,(ha.tendsto z).eventually (Ioo_mem_nhds hx.1 hx.2),
    (hb.tendsto z).eventually (Ioo_mem_nhds hx.1 hx.2),(hq.tendsto z).eventually (Ioo_mem_nhds ht.1 ht.2)] with p h₁ h₂ h₃ h₄ s ht' v hx'
  exact he h₁ (hi (hv ⟨ht.1.trans_le ht'.1,ht'.2.trans_lt h₄.2⟩)
    (hs ⟨(lt_min h₂.1 h₃.1).trans_le hx'.1,hx'.2.trans_lt (max_lt h₂.2 h₃.2)⟩))
def upward (F:E×ℝ→ℝ) (v:(E×ℝ)×E):=fderiv ℝ F v.1 (v.2,0)
lemma regular (h:AnalyticAt ℝ F (w,x)):ContinuousAt (upward F) ((w,x),d):=
  (h.fderiv.continuousAt.comp_of_eq continuousAt_fst rfl).clm_apply (continuousAt_snd.prodMk continuousAt_const)
lemma variation (h:AnalyticAt ℝ F (w,x)) (hd:fderiv ℝ F (w,x) (d,0)<a):
    ∀ᶠz:Key E in 𝓝 (w,x,d,0,x),holds (fun v=>DifferentiableAt ℝ F v.1 ∧ upward F v<a) z:=by
  apply universal
  filter_upwards [(continuous_fst.tendsto ((w,x),d)).eventually h.eventually_analyticAt,
    (regular (d:=d) h).eventually_lt_const hd] with p hp hd
  exact ⟨hp.differentiableAt,hd⟩
lemma shape (h:AnalyticAt ℝ F (w,x)) (hv:dr (dr F) (w,x)<0 ∨ 0<dr (dr (dr F)) (w,x)):
    ∀ᶠz:Key E in 𝓝 (w,x,d,0,x),holds (fun v=>DifferentiableAt ℝ (dr (dr F)) v.1) z ∧
    (holds (fun v=>dr (dr F) v.1<0) z ∨ holds (fun v=>0<dr (dr (dr F)) v.1) z):=by
  have h₂:=analytic (analytic h)
  have ht:=continuous_fst.tendsto ((w,x),d)
  refine (universal (ht.eventually (h₂.eventually_analyticAt.mono fun _ h=>h.differentiableAt))).and ?_
  rcases hv with hv|hv
  · exact (universal (ht.eventually (h₂.continuousAt.eventually_lt_const hv))).mono fun _ h=>.inl h
  exact (universal (ht.eventually ((analytic h₂).continuousAt.eventually_const_lt hv))).mono fun _ h=>.inr h
end Spire
end Chambers.Ascend.Dune.Zephyr.Tidepool
