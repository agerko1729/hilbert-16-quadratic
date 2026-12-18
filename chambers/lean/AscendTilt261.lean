import AscendMotion261

/-! At a multiple contact a moving return radius can be used to
improve its slope. At a cubic contact the slope improvement comes
from the pressure derivative alone. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Motion
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {D : E → ℝ} {x v a u : E}

theorem increase [CompleteSpace E] (h : AnalyticAt ℝ D x) (ht : col D u x=0) (hb : 0<col D a x)
    (hq : Q D x u u=0 → 0<Q D x u v * col D a x - col D v x * Q D x u a) :
    ∃ c : ℝ, ∃ g : Fix D x (v+c • u) a, 0<deriv (fun t => col D u (g.path (x,t))) 0 := by
  let A := Q D x v u - (col D v x / col D a x)*Q D x a u
  have choice : ∃ c : ℝ, 0<A+c*Q D x u u := by
    by_cases hz : Q D x u u=0
    · refine ⟨0,?_⟩
      have hh := hq hz
      rw [Q_symm h u v,Q_symm h u a] at hh
      have hv : A*col D a x=Q D x v u*col D a x-col D v x*Q D x a u := by
        unfold A
        field_simp
      simp only [zero_mul,add_zero]
      exact pos_of_mul_pos_left (hv.symm ▸ hh) hb.le
    refine ⟨(1-A)/(Q D x u u),?_⟩
    rw [div_mul_cancel₀ _ hz]
    linarith
  obtain ⟨c,hc⟩ := choice
  obtain ⟨g⟩ := fix h (v+c • u) a hb.ne'
  refine ⟨c,g,?_⟩
  have hd := (col_D (a:=u) h (g.velocity h hb.ne') g.origin).deriv
  simp only [Function.comp_def] at hd
  rw [hd]
  change fderiv ℝ D x u=0 at ht
  have he : col D (v+c • u) x=col D v x := by simp [col,map_add,map_smul,ht]
  rw [he]
  simp only [A,Q] at hc
  simp only [Q,map_sub,map_add,map_smul,sub_apply,add_apply,smul_apply,smul_eq_mul]
  linarith only [hc]

omit [NormedSpace ℝ E] in
theorem duration {P : E × ℝ → Prop} (h : ∀ᶠ z in 𝓝 (x,(0:ℝ)), P z) :
    ∃ T>0, ∀ᶠ w in 𝓝 x, ∀ t∈Icc 0 T, P (w,t) := by
  obtain ⟨U,hU,V,hV,hh⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨l,r,hr,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  refine ⟨r/2,half_pos hr.2,?_⟩
  filter_upwards [hU] with w hw t ht
  exact hh ⟨hw,hs ⟨hr.1.trans_le ht.1,ht.2.trans_lt (half_lt_self hr.2)⟩⟩

theorem spread {G : E × ℝ → ℝ} (h : AnalyticAt ℝ G (x,0))
    (hd : 0<deriv (fun t => G (x,t)) 0) :
    ∀ᶠ z in 𝓝 (x,(0:ℝ)), 0 < deriv (fun t => G (z.1,t)) z.2 := by
  have hc (z : E × ℝ) (hh : AnalyticAt ℝ G z) :
      deriv (fun t => G (z.1,t)) z.2=col G (0,1) z := by
    have hv : HasDerivAt (fun t : ℝ => (z.1,t)) (0,1) z.2 :=
      (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)
    exact (hh.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq z.2 hv rfl).deriv
  rw [hc (x,0) h] at hd
  filter_upwards [(col_reg h (0,1)).continuousAt.eventually_mem (Ioi_mem_nhds hd),h.eventually_analyticAt]
    with z hz hh
  rwa [hc z hh]

theorem Fix.improves (g : Fix D x v a) (h : AnalyticAt ℝ D x)
    (hv : 0<deriv (fun t => col D u (g.path (x,t))) 0) :
    ∀ᶠ z in 𝓝 (x,(0:ℝ)), 0≤z.2 → col D u z.1 ≤ col D u (g.path z) := by
  let G := col D u ∘ g.path
  have hc : AnalyticAt ℝ G (x,0) := by
    have hh : AnalyticAt ℝ (col D u) (g.path (x,0)) := by rw [g.origin];exact col_reg h u
    exact hh.comp g.smooth
  obtain ⟨T,hT,hs⟩ := duration (spread hc hv)
  filter_upwards [continuousAt_fst.eventually hs,continuousAt_fst.eventually g.begins,
    continuousAt_snd.eventually_mem (Iio_mem_nhds hT)] with z hs hb ht ht'
  have ha : StrictMonoOn (fun t => G (z.1,t)) (Icc 0 T) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t hh => (differentiableAt_of_deriv_ne_zero (hs t hh).ne').continuousAt.continuousWithinAt)
      (fun t hh => hs t (interior_subset hh))
  have hj := ha.monotoneOn ⟨le_rfl,hT.le⟩ ⟨ht',ht.le⟩ ht'
  simpa only [G,Function.comp_apply,hb,Prod.mk.eta] using hj

end Chambers.Ascend.Motion
