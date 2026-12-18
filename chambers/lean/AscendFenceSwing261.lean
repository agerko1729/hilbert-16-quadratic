import AscendMixedExclusion261

/-! Backward oscillation only needs a compact past contained in
the finite upper half-plane, and does not need an invariant graph. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles Confinement
open Bautin (model)
open Bautin.Sky.Flight (past)
variable {p : Params} {m : Plane} {z : ℝ → Space} {G : Orbit} {x y : ℝ}

def aboveHalf : Set Space := {v | 0<v.2 ∧ 0<(affine v).2}

theorem Well.half_extrema (h : Well p m) (hz : Trajectory (model p) z)
    (hp : past z⊆aboveHalf) (he : ∀ v∈past z, affine v≠m) {s : ℝ} (hs : s≠0) :
    ∃ v∈Limit.omega (fun t => z (-t)), 0<s*p.R (affine v).2 := by
  let S := Limit.omega (fun t => z (-t))
  have hrev := Limit.reverse_solution hz.solution
  have hc : IsCompact S := disk_compact.of_isClosed_subset isClosed_setOfPred_clusterPt
    (fun _ hv => Limit.in_disk hrev hv)
  have hS : S.Nonempty := by
    obtain ⟨w,_,hw⟩ := disk_compact.exists_mapClusterPt_of_frequently (l:=atTop)
      (Eventually.of_forall hrev.mem).frequently
    exact ⟨w,hw⟩
  have hcont : ContinuousOn (fun v => s*(affine v).2) S := fun v hv =>
    (continuousAt_const.mul (Wheel.chart_cont (hp (alpha_past hv)).1).snd).continuousWithinAt
  obtain ⟨v,hv,hmin⟩ := hc.exists_isMinOn hS hcont
  obtain ⟨a,ha,ha₀,ha'⟩ := Limit.travels hrev hv
  let b := fun t => a (-t)
  have hb : Solution (model p) b := by
    simpa only [smul_smul,neg_mul_neg,one_mul,one_smul] using Limit.reverse_solution ha
  have hb' : ∀ t, b t∈past z := fun t => alpha_past (ha' _)
  have h₀ : b 0=v := by simpa [b] using ha₀
  have hW : ∀ t, 0<(b t).2 := fun t => (hp (hb' t)).1
  have hy := (hp (hb' 0)).2
  have hm : vel (model p) (affine (b 0))≠0 := by
    intro hm
    exact he _ (hb' 0) (h.unique _ hy ((evalu _ _).trans hm))
  have hh := hb.trajectory (s:=0) (fun e => hm (finite_zero (hW _).ne' e).2)
  refine ⟨v,hv,?_⟩
  rw [←h₀]
  exact extremal_force hh hW hm hy hs (fun t => by rw [h₀];exact hmin (ha' _))

theorem Well.half_swing (h : Well p m) (hz : Trajectory (model p) z)
    (hp : past z⊆aboveHalf) (he : ∀ v∈past z, affine v≠m) :
    ∃ a b, a<b ∧ b<0 ∧ (affine (z a)).2<m.2 ∧ m.2<(affine (z b)).2 := by
  obtain ⟨v,hv,h₁⟩ := h.half_extrema hz hp he (s:=1) one_ne_zero
  obtain ⟨w,hw,h₂⟩ := h.half_extrema hz hp he (s:= -1) (by norm_num)
  have hu := hp (alpha_past hv)
  have ht := hp (alpha_past hw)
  rw [one_mul,(h.sign_R hu.2).1] at h₁
  rw [neg_one_mul,neg_pos,(h.sign_R ht.2).2] at h₂
  obtain ⟨b,hb,hB⟩ := Limit.visit hw ((Wheel.chart_cont ht.1).snd.eventually_mem (Ioi_mem_nhds h₂)) 0
  obtain ⟨a,ha,hA⟩ := Limit.visit hv ((Wheel.chart_cont hu.1).snd.eventually_mem (Iio_mem_nhds h₁)) b
  exact ⟨-a,-b,neg_lt_neg ha,neg_neg_of_pos hb,hA,hB⟩

theorem half_past_pos (hz : Trajectory (model p) z) (hp : past z⊆aboveHalf) : ∀ t, 0<(z t).2 :=
  hz.height_pos (hp (subset_closure ⟨0,by simp,rfl⟩)).1

theorem Well.half_previous (h : Well p m) (hz : Trajectory (model p) z)
    (hp : past z⊆aboveHalf) (he : ∀ v∈past z, affine v≠m) :
    ∃ t, t<0 ∧ m.1<(affine (z t)).1 ∧ (affine (z t)).2=m.2 := by
  have hw := half_past_pos hz hp
  obtain ⟨a,b,hab,hb,ha,hh⟩ := h.half_swing hz hp he
  let y := fun t => m.2-(affine (z t)).2
  have hy (t : ℝ) : HasDerivAt y (-((z t).2*(vel (model p) (affine (z t))).2)) t := by
    have hv : HasDerivAt (fun t => (affine (z t)).2) ((z t).2*(vel (model p) (affine (z t))).2) t :=
      (hz.affine_rate (hw t).ne').snd
    exact hv.const_sub m.2
  by_contra! hn
  have hc := Excursion.upcross hab (fun t _ => (hy t).differentiableAt) (by
    intro t ht ht'
    have hneg := ht.2.trans_lt hb
    have heq := (sub_eq_zero.mp ht').symm
    have hx : (affine (z t)).1<m.1 := by
      apply lt_of_le_of_ne
      · exact le_of_not_gt (fun hh => hn t hneg hh heq)
      intro h₁
      exact he _ (subset_closure ⟨t,hneg.le,rfl⟩) (Prod.ext h₁ heq)
    rw [(hy t).deriv,←evalu,←launch_at heq,h.launch_rate]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (hw t) (mul_neg_of_neg_of_pos (sub_neg.mpr hx) h.upper)))
    (sub_nonneg.mpr ha.le)
  exact (sub_neg.mpr hh).not_ge hc.le

theorem Well.half_predecessor (h : Well p m) (hz : Trajectory (model p) z)
    (hp : past z⊆aboveHalf) (he : ∀ v∈past z, affine v≠m)
    (hx : 0<x) (h₀ : affine (z 0)=launch m x) :
    ∃ t y, t<0 ∧ 0<y ∧ affine (z t)=launch m y ∧
      p.field.FirstHit (markRay m) (launch m y) (launch m x) := by
  have hw := half_past_pos hz hp
  obtain ⟨a,ha,ha₁,ha₂⟩ := h.half_previous hz hp he
  obtain ⟨b,hb,hb'⟩ := h.before hz (hw _) hx h₀
  have hc : Continuous (affine ∘ z) := continuous_iff_continuousAt.mpr fun t =>
    (hz.affine_rate (hw t).ne').continuousAt
  let S := Icc a b ∩ {t | m.1≤(affine (z t)).1 ∧ (affine (z t)).2=m.2}
  have hk : IsCompact S := isCompact_Icc.inter_right
    ((isClosed_le continuous_const hc.fst).inter (isClosed_eq hc.snd continuous_const))
  have hi : a∈S := ⟨⟨le_rfl,le_of_not_gt (fun e => (hb' _ ⟨e,ha⟩).ne ha₂)⟩,ha₁.le,ha₂⟩
  obtain ⟨t,ht,hm⟩ := hk.exists_isMaxOn ⟨_,hi⟩ continuous_id.continuousOn
  have hneg := ht.1.2.trans_lt hb
  have hpos := lt_of_le_of_ne ht.2.1 (fun e => he _ (subset_closure ⟨t,hneg.le,rfl⟩) (Prod.ext e.symm ht.2.2))
  have h₁ := (launch_at ht.2.2).symm
  have hh : ∀ s∈Ioo t 0, affine (z s)∉markRay m := by
    rintro s hs ⟨r,hr,hv⟩
    have hy : (affine (z s)).2=m.2 := by rw [←hv];simp [launch]
    have hs' : s≤b := le_of_not_gt (fun e => (hb' _ ⟨e,hs.2⟩).ne hy)
    have hc : m.1≤(affine (z s)).1 := by rw [←hv];exact le_add_of_nonneg_right hr.le
    exact hs.1.not_ge (hm ⟨⟨ht.1.1.trans hs.1.le,hs'⟩,hc,hy⟩)
  have hr := clock_hit hz hw hneg hh
  rw [h₁,h₀,model_field] at hr
  exact ⟨t,_,hneg,sub_pos.mpr hpos,h₁,hr⟩

theorem Well.half_exterior (h : Well p m) (hp : p.field.PeriodicOrbit G)
    (hs : Surrounds G m) (hm : launch m x∈G) (hx : 0<x)
    (hz : Trajectory (model p) z) (hw : past z⊆aboveHalf)
    (h₀ : affine (z 0)=launch m y) (hy : x<y) : ∀ v∈past z, affine v≠m := by
  obtain ⟨v,hv,hn,⟨T,hT,hP⟩,rfl⟩ := hp
  let L : Loop p.field := ⟨v,hv,hn,T,hT,hP⟩
  let B := Perko.Chart.frame
  obtain ⟨r⟩ := NestAnnulus.radius L (horiz p) h.zero hs
  have he := NestAnnulus.unique_hit L (horiz p) h.zero hs r.pos hx r.hit hm
  have hout : affine (z 0)∉B.chords L := by
    rw [h₀,r.interval y (hx.trans hy).le,he]
    exact hy.not_ge
  have hin : m∈B.chords L \ range L.z := by
    refine ⟨?_,?_⟩
    · simpa only [show launch m 0=m by simp [launch]] using (r.interval 0 le_rfl).mpr r.pos.le
    rintro ⟨t,ht⟩
    exact L.regular t (ht.symm ▸ h.zero)
  have ho := B.open_disk (horiz p) L
  have hp₀ : z 0∈past z := subset_closure ⟨0,by simp,rfl⟩
  have hpos := hz.height_pos (hw hp₀).1
  intro w hw' he'
  have hW := (Wheel.chart_cont (hw hw').1).eventually_mem (ho.mem_nhds (he'.symm ▸ hin))
  obtain ⟨a,ha,t,ht,rfl⟩ := mem_closure_iff_nhds.mp hw' _ hW
  exact hout ((clock_chords hz hpos (horiz p) L t 0).mp ha.1)

theorem half_past_max (hz : Trajectory (model p) z) (hp : past z⊆aboveHalf)
    (he : affine (z 0)=launch m x) :
    ∃ (r : ℝ) (v : Space), x≤r ∧ v∈past z ∧ affine v=launch m r ∧
      ∀ y a, a∈past z → affine a=launch m y → y≤r := by
  have hc : IsCompact (affine '' past z) := (Bautin.Sky.Flight.compact_past hz.solution).image_of_continuousOn
    (fun a ha => (Wheel.chart_cont (hp ha).1).continuousWithinAt)
  let T := affine '' past z ∩ {a : Plane | a.2=m.2}
  have h₀ : z 0∈past z := subset_closure ⟨0,by simp,rfl⟩
  have hx : launch m x∈T := ⟨⟨_,h₀,he⟩,by simp [launch]⟩
  have hh : IsCompact T := hc.inter_right (isClosed_eq continuous_snd continuous_const)
  obtain ⟨b,⟨⟨w,hw,hew⟩,hy⟩,hb⟩ := hh.exists_isMaxOn ⟨_,hx⟩ continuous_fst.continuousOn
  have h₁ : b=launch m (b.1-m.1) := Prod.ext (by simp [launch]) (by simpa [launch] using hy)
  have hu : ∀ s, launch m s∈T → s≤b.1-m.1 := by
    intro s hs
    have hv : m.1+s≤b.1 := hb hs
    linarith only [hv]
  exact ⟨_,w,hu x hx,hw,hew.trans h₁,fun y a h₁ h₂ => hu y ⟨⟨a,h₁,h₂⟩,by simp [launch]⟩⟩

end Chambers.Ascend
