import AscendFenceRobust261

/-! A compactified set of tangent data along a mixed
separatrix. The large-ordinate fibre is a singleton. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Flight
open FourCycles (Params)
open Ascend (Base)
variable {p : Params} (u : Flight p) {y : ℝ} {v : Base}

def wing (y : ℝ) := y/(1+y)
theorem wing_range (hy : 0<y) : wing y∈Ioo 0 1 :=
  ⟨div_pos hy (by linarith),(div_lt_one (by linarith)).mpr (by linarith)⟩
theorem wing_id (hy : 0<y) : 1-wing y=1/(1+y) := by unfold wing;field_simp;ring
def sheet (y : ℝ) : Base := (wing y,u.tangent y,u.ratioTerm y)
def swept := closure (u.sheet '' Ioi 0)

theorem sheet_mem (hy : 0<y) : u.sheet y∈u.swept := subset_closure ⟨y,hy,rfl⟩
theorem swept_mem (hv : v∈u.swept) : v.1∈Icc 0 1 :=
  closure_minimal (by rintro _ ⟨y,hy,rfl⟩; exact Ioo_subset_Icc_self (wing_range hy))
    (isClosed_Icc.preimage continuous_fst) hv
theorem swept_compact : IsCompact u.swept := by
  obtain ⟨A,_,hA⟩ := u.tangent_bound
  obtain ⟨B,_,hB⟩ := u.ratio_bound
  have h : IsCompact (Icc (0:ℝ) 1 ×ˢ (Icc (-A) A ×ˢ Icc (-B) B)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  refine h.of_isClosed_subset isClosed_closure (closure_minimal ?_ h.isClosed)
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨Ioo_subset_Icc_self (wing_range hy),abs_le.mp (hA y hy),abs_le.mp (hB y hy)⟩

theorem swept_high (hv : v∈u.swept) (he : v.1=1) : v.2=(slope u.b,0) := by
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp hv
  choose y hy ha using hz
  have h₁ : Tendsto (fun n => wing (y n)) atTop (𝓝 1) := by
    rw [←he]
    exact ht.fst_nhds.congr' (Eventually.of_forall fun n => congrArg Prod.fst (ha n).symm)
  have hh : Tendsto y atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    let a := |b|+1
    have hpos : 0<a := by unfold a;positivity
    filter_upwards [h₁.eventually (Ioi_mem_nhds (wing_range hpos).2)] with n hn
    have hn' : 0<y n := hy n
    have hk := (div_lt_div_iff₀ (add_pos zero_lt_one hpos) (add_pos zero_lt_one hn')).mp hn
    have he : a<y n := by linarith only [hk]
    exact (le_abs_self b).trans ((le_add_of_nonneg_right zero_le_one).trans he.le)
  have h₂ := (u.end_high.prodMk_nhds u.ratioTerm_high).comp hh
  exact tendsto_nhds_unique ht.snd_nhds (h₂.congr' (Eventually.of_forall fun n => congrArg Prod.snd (ha n)))

def bend (c y : ℝ) := u.tangent y+c/(1+y)
def bendRate (c y : ℝ) := u.ratioTerm y-c*y/(1+y)^2

theorem bend_deriv (hy : 0<y) (c : ℝ) : HasDerivAt (u.bend c) (u.bendRate c y / y) y := by
  have he := (hasDerivAt_const y c).fun_div ((hasDerivAt_id' y).const_add 1) (by positivity)
  apply ((u.tangent_rate hy).fun_add he).congr_deriv
  dsimp [bendRate]
  field_simp
  ring

theorem tail_bend (c : ℝ) : Tendsto (u.bend c) atTop (𝓝 (slope u.b)) ∧
    Tendsto (u.bendRate c) atTop (𝓝 0) := by
  have hg : Tendsto (fun y : ℝ => 1+y) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  have ht : Tendsto (fun y : ℝ => (1+y)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hg
  have hj := (ht.const_mul c).mul (ht.const_sub 1)
  simp only [mul_zero,sub_zero,zero_mul] at hj
  have he : Tendsto (fun y => c*y/(1+y)^2) atTop (𝓝 0) := by
    apply hj.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
    field_simp;ring
  unfold bend bendRate
  constructor
  · simpa only [div_eq_mul_inv,mul_zero,add_zero] using u.end_high.add (ht.const_mul c)
  simpa only [sub_zero] using u.ratioTerm_high.sub he

theorem bend_bound (c : ℝ) : ∃ C, 0<C ∧ ∀ y, 0<y → |u.bend c y|≤C := by
  refine bounded_positive (a:=u.firstValue+c/(1+0)) (fun _ h => (u.bend_deriv h c).continuousAt) ?_ (u.tail_bend c).1
  exact u.tangent_low.add ((show ContinuousAt (fun y : ℝ => c/(1+y)) 0 by
    fun_prop (disch:=norm_num)).tendsto.mono_left nhdsWithin_le_nhds)

theorem bendRate_bound (c : ℝ) : ∃ C, 0<C ∧ ∀ y, 0<y → |u.bendRate c y|≤C := by
  have hr (y : ℝ) (hy : 0≤y) : ContinuousAt (fun y : ℝ => c*y/(1+y)^2) y := by
    fun_prop (disch:=positivity)
  exact bounded_positive (fun _ h => (u.ratioTerm_cont h).sub (hr _ h.le))
    (u.ratioTerm_low.sub ((hr _ le_rfl).tendsto.mono_left nhdsWithin_le_nhds)) (u.tail_bend c).2

end Chambers.Bautin.Sky.Flight
