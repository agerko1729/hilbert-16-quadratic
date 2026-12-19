import AscendRimCap261
import AscendDaleClose261
import AscendFenceMin261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Rim
open FourCycles (Params)
variable {p : Params} (u : Rim p) {v : Space} {z : ℝ → Space}

theorem boundary_start (hf : (Limit.fixed (model p)).Finite) (hz : Solution ((-1:ℝ) • model p) z)
    (hc : ∀ t, z t∈closure u.inside) (h₀ : z 0∉u.inside) :
    Tendsto z atTop (𝓝 west) ∨ Tendsto z atTop (𝓝 u.arc.b) := by
  by_cases hp : 0<(z 0).2
  · have hg := Limit.reverse_solution hz
    rw [smul_smul,neg_one_mul,neg_neg,one_smul] at hg
    have hm : compact (model p) (z 0)≠0 := by
      intro he
      obtain ⟨hy,hh⟩ := u.inside_limit (hc 0) hp
      rw [u.span_run,(finite_zero hp.ne' he).2,Prod.snd_zero,sub_zero] at hh
      apply h₀
      refine ⟨hp,hy,?_⟩
      rw [u.span_run,(finite_zero hp.ne' he).2,Prod.snd_zero,sub_zero]
      exact u.run_pos hy
    have htr := hg.trajectory (s:=0) (by simpa using hm)
    obtain ⟨t,ht⟩ := (u.leaves htr (s:=0) (by simpa using hp) (by simpa using hc 0) (by simpa using h₀)).exists
    exact (ht (hc _)).elim
  have hw : ∀ t, (z t).2=0 := by
    intro t
    apply le_antisymm _ (hz.mem t).2
    by_contra! ht
    by_cases hz' : compact ((-1:ℝ) • model p) (z 0)=0
    · rw [hz.const_of_zero hz'] at ht
      exact hp ht
    exact hp ((hz.trajectory hz').height_pos ht 0)
  have he : ∀ v∈Limit.omega z, v.2=0 := Wheel.omega_sub
    (isClosed_eq continuous_snd continuous_const) (Eventually.of_forall hw)
  obtain ⟨a,ha,hz',ht⟩ := Limit.end_eq hz (Limit.equator_end hz (by rwa [Limit.fixed_reverse]) he)
  have h₁ := isClosed_closure.mem_of_tendsto ht (Eventually.of_forall hc)
  have h₂ : a.2=0 := (isClosed_eq continuous_snd continuous_const).mem_of_tendsto ht (Eventually.of_forall hw)
  rw [smul_compact,neg_one_smul,neg_eq_zero] at hz'
  rcases u.fixed_cap h₁ h₂ ha hz' with rfl|rfl
  · exact .inl ht
  exact .inr ht


variable {n : ℝ}
open Flight (future)

theorem barrier_cont (hv : v∈u.inside) : ContinuousAt (u.barrier n) v :=
  (((u.span_cont _ hv.2.1).comp (Wheel.chart_cont hv.1)).log hv.2.2.ne').add
    (continuousAt_const.mul (continuousAt_snd.log hv.1.ne'))

theorem growth_rates (h : Flight.Upweight u.arc n) : 0<u.limitRate n west ∧ 0<u.limitRate n u.arc.b := by
  have he (v : Space) (hv : v.2=0) : u.limitRate n v=u.arc.limitRate n v := by
    rw [limitRate,Flight.limitRate,u.radial_eq hv,u.qeq,u.keq]
  rw [he _ rfl,he _ u.arc.north.pole]
  exact u.arc.growth_rates h

theorem floor_rate (n : ℝ) : ∃ C, ∀ v∈disk, v∈u.inside → -u.dlog n v≤C := by
  obtain ⟨M,_,hM⟩ := u.term_bound
  let f := fun v : Space => -((1+p.q)*v.1.1-M*v.1.2+(1-p.A+p.q*off p)*v.2-n*radial (model p) v)
  have hc : Continuous f := by unfold f radial hom;fun_prop
  obtain ⟨B,hB⟩ := disk_compact.bddAbove_image hc.continuousOn
  refine ⟨B,fun v hv hs => le_trans ?_ (hB (mem_image_of_mem _ hv))⟩
  have ht := mul_le_mul_of_nonneg_right ((abs_le.mp (hM _ hs.2.1)).1) (u.inside_cap hs).1.le
  unfold dlog drift f
  linarith only [ht]

theorem growth (hw : v.2=0) (hy : 0≤v.1.2) (hr : -u.limitRate n v<0) :
    ∃ (U : Set Space) (d : ℝ), IsOpen U ∧ v∈U ∧ d<0 ∧ ∀ w∈U, w∈u.inside → -u.dlog n w≤d := by
  obtain ⟨d,hd,hd'⟩ := exists_between hr
  have hv : Tendsto id (𝓝[u.inside] v) (𝓝 v) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h : ∀ᶠ w in 𝓝[u.inside] v, 0<(id w).2 ∧ 0<(affine (id w)).2 :=
    eventually_mem_nhdsWithin.mono fun _ h => ⟨h.1,h.2.1⟩
  have hh := (u.boundary_rate hv hw hy h).neg.eventually (gt_mem_nhds hd)
  obtain ⟨U,ho,hU,hs⟩ := mem_nhdsWithin.mp hh
  exact ⟨U,d,ho,hU,hd',fun w hw hw' => (hs ⟨hw,hw'⟩).le⟩

theorem final_growth (hf : (Limit.fixed (model p)).Finite) (hw : Flight.Upweight u.arc n)
    (x : ℝ → Space) (hx : Solution ((-1:ℝ) • model p) x) (hc : ∀ t, x t∈closure u.inside) (h₀ : x 0∉u.inside) :
    ∃ (U : Set Space) (a d : ℝ), IsOpen U ∧ d<0 ∧ 0≤a ∧
      (∀ t, a≤t → x t∈U) ∧ (∀ v∈U, v∈u.inside → -u.dlog n v≤d) := by
  obtain ⟨v,hv,hy,ht,hz⟩ : ∃ v : Space, v.2=0 ∧ 0≤v.1.2 ∧ -u.limitRate n v<0 ∧ Tendsto x atTop (𝓝 v) := by
    rcases u.boundary_start hf hx hc h₀ with ht|ht
    · exact ⟨west,rfl,le_rfl,neg_neg_of_pos (u.growth_rates hw).1,ht⟩
    exact ⟨u.arc.b,u.arc.north.pole,u.arc.north.upper.le,neg_neg_of_pos (u.growth_rates hw).2,ht⟩
  obtain ⟨U,d,ho,he,hd,hW⟩ := u.growth hv hy ht
  obtain ⟨r,hr⟩ := eventually_atTop.mp (hz.eventually (ho.mem_nhds he))
  exact ⟨U,max 0 r,d,ho,hd,le_max_left _ _,fun t ht => hr t ((le_max_right _ _).trans ht),hW⟩

theorem trapped_future (hf : (Limit.fixed (model p)).Finite) (ht : 0<p.θ)
    (hz : Trajectory (model p) z) (h₀ : z 0∈u.inside) : future z⊆u.inside := by
  obtain ⟨n,hn⟩ := u.arc.weight_up (u.theta_eq ▸ ht)
  obtain ⟨C,hC⟩ := u.floor_rate n
  let w := fun t=>z (-t)
  let D := fun v=> -u.rate n v
  have hs (t : ℝ) (ht : t≤0) : w t∈u.inside := u.remains hz h₀ (neg_nonneg.mpr ht)
  have hd (t : ℝ) (ht : t≤0) : HasDerivAt (u.barrier n ∘ w) (D (w t)) t := by
    have h := u.log_rate hz n (-t) (hs t ht).1 (hs t ht).2.1 (hs t ht).2.2
    simpa only [w,D,Function.comp_def,mul_neg_one] using h.comp t (hasDerivAt_neg t)
  have hb (t : ℝ) (ht : t≤0) : D (w t)≤C :=
    (neg_le_neg (u.le_rate (hs t ht))).trans (hC _ (hz.mem (-t)) (hs t ht))
  have hh (x : ℝ → Space) (hx : Solution ((-1:ℝ) • model p) x) (hc : ∀ t, x t∈closure u.inside)
      (h₀ : x 0∉u.inside) : ∃ (U : Set Space) (a d : ℝ), IsOpen U ∧ d<0 ∧ 0≤a ∧
      (∀ t, a≤t → x t∈U) ∧ (∀ v∈U, v∈u.inside → D v≤d) := by
    obtain ⟨V,a,d,hV,h₁,h₂,h₃,h₄⟩ := u.final_growth hf hn x hx hc h₀
    exact ⟨V,a,d,hV,h₁,h₂,h₃,fun v hv hg => (neg_le_neg (u.le_rate hg)).trans (h₄ v hv hg)⟩
  obtain ⟨m,hm⟩ := Ascend.past_floor (D:=D) (Limit.reverse_solution hz.solution)
    hs (fun _ h => u.barrier_cont h) hd hb hh
  have hh : z '' Ici 0⊆u.level n m := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨hz.mem t,u.remains hz h₀ ht,by simpa only [neg_neg] using hm (-t) (neg_nonpos.mpr ht)⟩
  exact fun v hv => u.away hn.high (closure_mono hh hv)
end Chambers.Bautin.Sky.Rim
