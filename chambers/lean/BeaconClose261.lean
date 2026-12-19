import BeaconBridge261
open Set Filter Function MeasureTheory FourCycles
open ChamberPressure ChamberLoopBarrier ChamberNegativeRank
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Beacon
open ChamberNegativeAction (Range)
variable {f g:Branch} {p:Params} {q y x l u A h e s t:ℝ} {w:ℝ→ℝ}
open ChamberBranches (Bundle)
variable {k:ℝ→ℝ}
def blend (q:ℝ) (w k:ℝ→ℝ) (y:ℝ):=mass q w y*k y
def load (q:ℝ) (w k:ℝ→ℝ):= ∫ y in Ioi 0,blend q w k y
def Sound (q:ℝ) (w:ℝ→ℝ):=∀ k:ℝ→ℝ,(∀ y>0,ContinuousAt k y)→IntegrableOn (blend q w k) (Ioi 0)
theorem sound (b:Bundle p w l u h) (hp:Range p):Sound p.q w:=by
  intro k hk
  have hi:=((measured b hp.lower hp.upper).plain.mono_set (show Ioo l u⊆Ioi 0 from fun _ hy=>b.lo.trans hy.1))
  have hh:ContinuousOn k (Icc l u):=fun _ hy=>(hk _ (b.lo.trans_le hy.1)).continuousWithinAt
  have he:=hi.mul_continuousOn_of_subset hh measurableSet_Ioo isCompact_Icc Ioo_subset_Icc_self
  exact (he.integrable_of_forall_notMem_eq_zero (by
    intro x hx;rw [mass,←congrFun b.same x,E,b.rise.outside _ hx,b.fall.outside _ hx,sub_self,mul_zero,zero_mul])).integrableOn
namespace Test
variable (c:Test p)
theorem end_at (hp:Range p):Tendsto (base p) atTop (𝓝 0):=by
  have hq : 0 < 2*shift p.q := by unfold shift; linarith only [hp.lower]
  have H : Tendsto (fun y : ℝ => y^(-(2*shift p.q))/(1-p.A*y⁻¹)) atTop (𝓝 (0/(1-p.A*0))) :=
    (tendsto_rpow_neg_atTop hq).div
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_atTop_zero)) (by simp)
  rw [zero_div] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop p.A] with y hy
  have h0 := hp.apos.trans hy
  unfold base B
  rw [show 1-2*shift p.q= -(2*shift p.q)+1 by ring,Real.rpow_add_one h0.ne',
    show 1-p.A*y⁻¹=(y-p.A)/y by field_simp]
  field_simp
theorem close (hp:Range p) (b:Bundle p w l u h):
    ContinuousOn (c.prim b.f b.g) (Ici 0) ∧ Tendsto (c.prim b.f b.g) atTop (𝓝 (c.prim b.f b.g 0)):=by
  have hb:=bzero hp.apos (q:=shift p.q) (by unfold shift;linarith only [hp.upper])
  have hu:p.A∈Ioo l u:=⟨b.sectionL,b.sectionU⟩
  have hc:ContinuousAt (fun y=>c.η*base p y*E b.f b.g p.A) 0:=(continuousAt_const.mul hb.2).mul continuousAt_const
  have hz:c.prim b.f b.g 0=0:=by
    rw [c.outside b.rise b.fall hu (fun h=>b.lo.asymm h.1),base,hb.1,mul_zero,zero_mul]
  constructor
  · intro y hy
    apply ContinuousAt.continuousWithinAt
    rcases lt_or_eq_of_le (show 0 ≤ y from hy) with hy|hy
    swap
    · subst y
      apply hc.congr_of_eventuallyEq
      filter_upwards [eventually_lt_nhds b.lo] with y hy
      exact c.outside b.rise b.fall hu (fun h=>hy.asymm h.1)
    rcases eq_or_ne y l with rfl|hyl
    · exact c.endpoint hp b.lo b.sectionL.ne (.inl b.start) b.rise b.fall hu (by simp)
    rcases eq_or_ne y u with rfl|hyu
    · exact c.endpoint hp (hp.apos.trans b.sectionU) b.sectionU.ne'
        (b.stop.imp_right fun t=>⟨t.2.1,t.2.2.1⟩) b.rise b.fall hu (by simp)
    rcases eq_or_ne y p.A with rfl|hne
    · exact (c.here hp (b.rise.motion _ hu)).sub (c.here hp (b.fall.motion _ hu))
    exact ((c.gain hp hy hne (b.rise.live hyl hyu)).fun_sub
      (c.gain hp hy hne (b.fall.live hyl hyu))).continuousAt
  rw [hz]
  have ht:=((end_at hp).const_mul c.η).mul_const (E b.f b.g p.A)
  simp only [mul_zero,zero_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop u] with y hy
  exact (c.outside b.rise b.fall hu (fun h=>hy.asymm h.2)).symm
theorem vanishes (hp:Range p) (b:Bundle p w l u h):load p.q w c.kernel+c.η*residue p.q p.A w=0:=by
  have hi:=sound b hp _ c.cont
  have ho:=(measured b hp.lower hp.upper).centered.const_mul c.η
  let F:=c.prim b.f b.g
  let D:=c.prog w
  have hD:IntegrableOn D (Ioi 0):=hi.add ho
  obtain ⟨hc,hd⟩:=c.close hp b
  have hf : ∀ t : ℝ, 0 ≤ t → (∫ y in 0..t, D y)=F t-F 0 := by
    intro t ht
    apply integral_eq_of_hasDerivAt_off_countable_of_le F D ht
      (((countable_singleton u).insert l).insert p.A)
    · exact hc.mono Icc_subset_Ici_self
    · intro y hy
      obtain ⟨ha,hh⟩:=not_or.mp hy.2
      obtain ⟨hl,hu⟩:=not_or.mp hh
      refine ((c.gain hp hy.1.1 ha (b.rise.live hl hu)).fun_sub
        (c.gain hp hy.1.1 ha (b.fall.live hl hu))).congr_deriv ?_
      unfold D prog mass pole
      rw [←congrFun b.same y,←congrFun b.same p.A];unfold E;ring
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr (hD.mono_set (fun _ h=>h.1))
  have hT : Tendsto (fun t : ℝ => ∫ y in 0..t, D y) atTop (𝓝 (F 0-F 0)) := by
    apply (hd.sub_const (F 0)).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact (hf t ht).symm
  have hh:=tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hD tendsto_id) hT
  change (∫ y in Ioi 0,blend p.q w c.kernel y+c.η*pole (shift p.q) p.A w y)=_ at hh
  rw [integral_add hi ho,integral_const_mul,sub_self] at hh
  exact hh
end Test

end Chambers.Rock.Beacon
