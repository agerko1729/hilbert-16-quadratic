import RawRight261
import FoldDescent261

/-! Opening a quadratic fold while retaining every simple return.
    The sign parameter selects the direction of shear. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct
open FourCycles.DoubleParams
variable {D : ℝ × ℝ → ℝ} {x : ℝ} {W : Set (ℝ × ℝ)}

theorem left_branch (hw : W ∈ 𝓝 ((0:ℝ),x)) (ha : AnalyticAt ℝ D (0,x))
    (h₀ : D (0,x)=0) (hp : 0<deriv (fun t => D (t,x)) 0)
    (hs : ∀ᶠ r in 𝓝[<] x, D (0,r)<0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ r<x, (t,r)∈W ∧ D (t,r)=0 := by
  obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp (inter_mem hw ha.eventually_analyticAt)
  obtain ⟨a,b,hx,hv⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  obtain ⟨r,hr,hs⟩ := ((show ∀ᶠ r in 𝓝[<] x, r∈Ioo a x from Ioo_mem_nhdsLT hx.1).and hs).exists
  have hh (t : ℝ) (ht : t∈U) (y : ℝ) (hy : y∈Icc r x) :=
    h (show (t,y)∈U×ˢV from ⟨ht,hv ⟨hr.1.trans_le hy.1,hy.2.trans_lt hx.2⟩⟩)
  have hc : ContinuousAt (fun t => D (t,r)) 0 :=
    (hh _ (mem_of_mem_nhds hU) _ (left_mem_Icc.mpr hr.2.le)).2.continuousAt.comp
      (f:=fun t => (t,r)) (continuousAt_id.prodMk continuousAt_const)
  have hg := eventually_nhdsWithin_sign_eq_of_deriv_pos hp h₀
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds hU,
    (hc.eventually_lt_const hs).filter_mono nhdsWithin_le_nhds,hg.filter_mono nhdsWithin_le_nhds]
    with t ht hU hs hg
  change 0<t at ht
  rw [sub_zero,sign_pos ht,sign_eq_one_iff] at hg
  have hc : ContinuousOn (fun y => D (t,y)) (Icc r x) := fun y hy =>
    ((hh t hU y hy).2.continuousAt.comp (f:=fun y => (t,y))
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc hr.2.le hc ⟨hs.le,hg.le⟩
  exact ⟨y,hy.2.lt_of_ne (fun h => hg.ne' (h ▸ he)),(hh t hU y hy).1,he⟩

theorem right_branch (hw : W ∈ 𝓝 ((0:ℝ),x)) (ha : AnalyticAt ℝ D (0,x))
    (h₀ : D (0,x)=0) (hp : 0<deriv (fun t => D (t,x)) 0)
    (hs : ∀ᶠ r in 𝓝[>] x, D (0,r)<0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ r>x, (t,r)∈W ∧ D (t,r)=0 := by
  let f := fun q : ℝ × ℝ => (q.1,-q.2)
  have hf : AnalyticAt ℝ f (0,-x) := analyticAt_fst.prod analyticAt_snd.neg
  have he : f (0,-x)=(0,x) := by simp [f]
  have hz : (fun t => (D ∘ f) (t,-x))=(fun t => D (t,x)) := by ext; simp [f]
  have hv : ∀ᶠ r in 𝓝[<] (-x), (D∘f) (0,r)<0 := by
    have hh := eventually_nhdsWithin_iff.mp hs
    have ht : Tendsto (fun r : ℝ => -r) (𝓝 (-x)) (𝓝 x) := by simpa using continuous_neg.tendsto (-x)
    filter_upwards [self_mem_nhdsWithin,(ht.eventually hh).filter_mono nhdsWithin_le_nhds] with r hr hh
    change r < -x at hr
    exact hh (by simpa using neg_lt_neg hr)
  have hu := left_branch (hf.continuousAt.preimage_mem_nhds (he.symm ▸ hw)) ((he.symm ▸ ha).comp hf)
    ((congrFun hz 0).trans h₀) (hz.symm ▸ hp) hv
  filter_upwards [hu] with t h
  obtain ⟨r,hr,hs,hz⟩ := h
  exact ⟨-r,by simpa using neg_lt_neg hr,hs,hz⟩

theorem open_fold (hw : W ∈ 𝓝 ((0:ℝ),x)) (ha : AnalyticAt ℝ D (0,x))
    (h₀ : D (0,x)=0) (hp : 0<deriv (fun t => D (t,x)) 0)
    (hd : deriv (fun r => D (0,r)) x=0)
    (hc : deriv (deriv (fun r => D (0,r))) x<0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ r s, r<s ∧ (t,r)∈W ∧ D (t,r)=0 ∧ (t,s)∈W ∧ D (t,s)=0 := by
  have hf : AnalyticAt ℝ (fun r => D (0,r)) x :=
    ha.comp (f:=fun r => (0,r)) (analyticAt_const.prod analyticAt_id)
  have hl := left_branch hw ha h₀ hp (Moving.left_negative hf h₀ hd.ge (fun _ => hc))
  have hr := right_branch hw ha h₀ hp (Deformation.right_negative hf h₀ hd.le (fun _ => hc))
  filter_upwards [hl,hr] with t hl hr
  obtain ⟨r,hr',h₁,h₂⟩ := hl
  obtain ⟨s,hs,h₃,h₄⟩ := hr
  exact ⟨r,s,hr'.trans hs,h₁,h₂,h₃,h₄⟩

theorem open_hit (hw : W ∈ 𝓝 ((0:ℝ),x)) (ha : AnalyticAt ℝ D (0,x))
    (h₀ : D (0,x)=0) (hp : 0<deriv (fun t => D (t,x)) 0)
    (hc : deriv (fun r => D (0,r)) x=0 → deriv (deriv (fun r => D (0,r))) x<0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ r, (t,r)∈W ∧ D (t,r)=0 := by
  have hf : AnalyticAt ℝ (fun r => D (0,r)) x :=
    ha.comp (f:=fun r => (0,r)) (analyticAt_const.prod analyticAt_id)
  rcases le_total 0 (deriv (fun r => D (0,r)) x) with hd|hd
  · exact (left_branch hw ha h₀ hp (Moving.left_negative hf h₀ hd hc)).mono
      fun _ ⟨r,_,hr⟩ => ⟨r,hr⟩
  exact (right_branch hw ha h₀ hp (Deformation.right_negative hf h₀ hd hc)).mono
    fun _ ⟨r,_,hr⟩ => ⟨r,hr⟩

end Chambers.Sct
