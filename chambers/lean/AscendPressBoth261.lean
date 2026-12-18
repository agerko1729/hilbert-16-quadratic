import AscendPressStop261

/-! A strict upper or lower comparison graph excludes
a simultaneous connection with the same field. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Press
open FourCycles (Params)
variable {p : Params} (u : Flight p) {m n : ℝ → ℝ} {s : ℝ}

def tailD (p : Params) (x a b c : ℝ) :=
  (1-p.k*(a+b)-c)*x^2+(1-p.A+(2*p.q-1)*off p)*x*(1-x)-(g p+2*p.q*dip p)*(1-x)^2

theorem cannot (hr : ∀ {y}, 0<y → HasDerivAt m (n y/y) y)
    (hm : ∃ C,0<C ∧ ∀ y,0<y → |m y|≤C) (hn : ∃ C,0<C ∧ ∀ y,0<y → |n y|≤C)
    (hh : Tendsto m atTop (𝓝 (slope u.b))) (hk : Tendsto n atTop (𝓝 0))
    (he : ∀ y,0<y → 0<s*(res p (m y) y-n y*Flight.run p (m y) y)) : False := by
  obtain ⟨A,_,hA⟩ := u.tangent_bound
  obtain ⟨B,_,hB⟩ := hm
  obtain ⟨C,_,hC⟩ := hn
  let d := fun y => s*(u.tangent y-m y)
  let b := fun y => tailD p (Flight.wing y) (u.tangent y) (m y) (n y)
  let Q := fun y => Flight.rateQ p (u.sheet y)
  have hd (y : ℝ) (hy : 0<y) : HasDerivAt d (s*(u.ratioTerm y/y-n y/y)) y :=
    ((u.tangent_rate hy).fun_sub (hr hy)).const_mul s
  apply stop (b:=b) (Q:=Q) (B:=|s| *(A+B)) (fun y hy => (hd y hy).differentiableAt)
  · intro y hy
    have hv := mul_le_mul_of_nonneg_left ((abs_sub (u.tangent y) (m y)).trans (add_le_add (hA y hy) (hB y hy))) (abs_nonneg s)
    rw [←abs_mul] at hv
    exact (abs_le.mp hv).1
  · simpa only [sub_self,mul_zero] using (u.end_high.sub hh).const_mul s
  · exact fun y hy => u.rate_pos (u.sheet_mem hy)
  · intro y hy
    have ha : d y*b y+s*(res p (m y) y-n y*Flight.run p (m y) y)/(1+y)^2=deriv d y*(y*Q y) := by
      rw [(hd y hy).deriv]
      unfold d b Q tailD Flight.wing Flight.ratioTerm
      rw [u.rate_eq hy]
      have := u.run_pos hy
      field_simp
      unfold res Flight.run
      ring
    rw [←ha]
    exact lt_add_of_pos_right _ (div_pos (he y hy) (by positivity))
  · let S := Icc (-A) A ×ˢ Icc (-B) B ×ˢ Icc (-C) C
    have hs : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    let f := fun z : ℝ × Ascend.Base => tailD p z.1 z.2.1 z.2.2.1 z.2.2.2+Flight.rateQ p (z.1,z.2.1,0)
    have hc : Continuous f := by unfold f tailD Flight.rateQ;fun_prop
    have hv : ∀ᶠ y in 𝓝 (0:ℝ), ∀ z∈S,f (y,z)<0 := by
      apply hs.eventually_forall_of_forall_eventually
      intro z _
      have hp := u.good.positive
      have ht : 0<dip p := div_pos u.good.force (by positivity)
      have hv : f (0,z)<0 := by simp [f,tailD,Flight.rateQ];nlinarith only [ht,mul_pos hp ht]
      exact hc.continuousAt.eventually_mem (Iio_mem_nhds hv)
    have hw : Tendsto Flight.wing (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have h : ContinuousAt Flight.wing 0 := by unfold Flight.wing;fun_prop (disch:=norm_num)
      simpa [Flight.wing] using h.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    refine ⟨1,zero_lt_one,?_⟩
    filter_upwards [hw.eventually hv,eventually_mem_nhdsWithin] with y hy hp
    have hh := hy (u.tangent y,m y,n y) ⟨abs_le.mp (hA y hp),abs_le.mp (hB y hp),abs_le.mp (hC y hp)⟩
    change b y+Q y<0 at hh
    linarith only [hh]
  let G := fun z : ℝ × Ascend.Base => tailD p z.1 z.2.1 z.2.2.1 z.2.2.2
  have hc : Continuous G := by unfold G tailD;fun_prop
  have hpos : 0<G (1,slope u.b,slope u.b,0) := by
    have ht := (u.north.shape (sub_pos.mpr u.good.upper) u.good.endneg).2.2.1
    simp [G,tailD];linarith only [ht]
  have hw : Tendsto Flight.wing atTop (𝓝 1) := by
    have ht : Tendsto (fun y : ℝ => 1/(1+y)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    have hv : Tendsto (fun y : ℝ => 1-1/(1+y)) atTop (𝓝 1) := by simpa using ht.const_sub 1
    apply hv.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
    linarith only [Flight.wing_id hy]
  exact (hw.prodMk_nhds (u.end_high.prodMk_nhds (hh.prodMk_nhds hk))).eventually
    (hc.continuousAt.eventually_mem (Ioi_mem_nhds hpos))

theorem no_fence (f : Fence p) : ¬Nonempty (Flight p) := by
  rintro ⟨u⟩
  exact cannot u (s:=1) f.tangent_rate f.tangent_bound f.ratio_bound
    (by rw [u.same_slope f.arc f.qeq f.ceq];exact f.end_high) f.ratioTerm_high
    (fun y hy => mul_pos zero_lt_one (sub_pos.mpr (f.strict y hy)))

theorem no_roof (f : Roof p) : ¬Nonempty (Flight p) := by
  rintro ⟨u⟩
  exact cannot u (s:=-1) f.tangent_rate f.tangent_bound f.ratio_bound
    (by rw [u.same_slope f.arc f.qeq f.ceq];exact f.end_high) f.ratioTerm_high
    (fun y hy => mul_pos_of_neg_of_neg (by norm_num) (sub_neg.mpr (f.strict y hy)))

end Chambers.Bautin.Sky.Press