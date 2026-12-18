import AscendMixedCap261

/-! Uniform bounds and local decay of the logarithmic cofactor. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Flight
open FourCycles (Params)
variable {p : Params} (u : Flight p) {v : Space} {n : ℝ}

theorem barrier_cont (hv : v∈u.inside) : ContinuousAt (u.barrier n) v :=
  (((u.span_cont _ hv.2.1).comp (Wheel.chart_cont hv.1)).log hv.2.2.ne').add
    (continuousAt_const.mul (continuousAt_snd.log hv.1.ne'))

theorem cap_rate (n : ℝ) : ∃ C, ∀ v∈disk, v∈u.inside → u.dlog n v≤C := by
  obtain ⟨M,_,hM⟩ := u.term_bound
  let f := fun v : Space => (1+p.q)*v.1.1+M*v.1.2+(1-p.A+p.q*off p)*v.2-n*radial (model p) v
  have hc : Continuous f := by unfold f radial hom;fun_prop
  obtain ⟨B,hB⟩ := disk_compact.bddAbove_image hc.continuousOn
  refine ⟨B,fun v hv hs => le_trans ?_ (hB (mem_image_of_mem _ hv))⟩
  have ht := mul_le_mul_of_nonneg_right ((abs_le.mp (hM _ hs.2.1)).2) (u.inside_cap hs).1.le
  unfold dlog drift f
  linarith only [ht]

theorem decay (hw : v.2=0) (hy : 0≤v.1.2) (hr : u.limitRate n v<0) :
    ∃ (U : Set Space) (d : ℝ), IsOpen U ∧ v∈U ∧ d<0 ∧ ∀ w∈U, w∈u.inside → u.dlog n w≤d := by
  obtain ⟨d,hd,hd'⟩ := exists_between hr
  have hv : Tendsto id (𝓝[u.inside] v) (𝓝 v) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h : ∀ᶠ w in 𝓝[u.inside] v, 0<(id w).2 ∧ 0<(affine (id w)).2 :=
    eventually_mem_nhdsWithin.mono fun _ h => ⟨h.1,h.2.1⟩
  have hh := (u.boundary_rate hv hw hy h).eventually (gt_mem_nhds hd)
  obtain ⟨U,ho,hU,hs⟩ := mem_nhdsWithin.mp hh
  exact ⟨U,d,ho,hU,hd',fun w hw hw' => (hs ⟨hw,hw'⟩).le⟩

theorem final_decay (hf : (Limit.fixed (model p)).Finite) (hw : Weight u n)
    (x : ℝ → Space) (hx : Solution (model p) x) (hc : ∀ t, x t∈closure u.inside) (h₀ : x 0∉u.inside) :
    ∃ (U : Set Space) (a d : ℝ), IsOpen U ∧ d<0 ∧ 0≤a ∧
      (∀ t, a≤t → x t∈U) ∧ (∀ v∈U, v∈u.inside → u.dlog n v≤d) := by
  obtain ⟨v,hv,hy,ht,hz⟩ : ∃ v : Space, v.2=0 ∧ 0≤v.1.2 ∧ u.limitRate n v<0 ∧ Tendsto x atTop (𝓝 v) := by
    rcases u.boundary_end hf hx hc h₀ with ht|ht
    · exact ⟨west,rfl,le_rfl,(u.saddle_rates hw).1,ht⟩
    exact ⟨u.b,u.north.pole,u.north.upper.le,(u.saddle_rates hw).2,ht⟩
  obtain ⟨U,d,ho,he,hd,hW⟩ := u.decay hv hy ht
  obtain ⟨r,hr⟩ := eventually_atTop.mp (hz.eventually (ho.mem_nhds he))
  exact ⟨U,max 0 r,d,ho,hd,le_max_left _ _,fun t ht => hr t ((le_max_right _ _).trans ht),hW⟩

end Chambers.Bautin.Sky.Flight
