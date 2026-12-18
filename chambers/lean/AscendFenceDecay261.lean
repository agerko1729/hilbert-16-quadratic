import AscendFenceRegion261

/-! A strict fence inherits the boundary decay of its reference
connection since the two angular coefficients agree. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Fence
open FourCycles (Params)
open Flight (weighed)
variable {p : Params} (u : Fence p) {v : Space} {n : ℝ}
variable {ι : Type*} {l : Filter ι} {z : ι → Space}

theorem keq : p.k=u.ref.k := by simp only [Params.k,u.qeq]
theorem theta_eq : p.θ=u.ref.θ := by simp only [Params.θ,Params.k,u.qeq,u.ceq]
theorem radial_eq (hw : v.2=0) : radial (model p) v=radial (model u.ref) v := by
  simp [radial,hom,model,hw,u.qeq,u.ceq]

theorem term_bound : ∃ C, 0<C ∧ ∀ y, 0<y → |u.term y|≤C := by
  obtain ⟨A,hA,ha⟩ := u.tangent_bound
  obtain ⟨B,hB,hb⟩ := u.ratio_bound
  refine ⟨1+|p.k| *A+B,by positivity,?_⟩
  intro y hy
  unfold term
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans ?_) (hb _ hy))
  rw [abs_one,abs_mul]
  gcongr
  exact ha _ hy

theorem term_high : Tendsto u.term atTop (𝓝 (1-p.k*slope u.arc.b)) := by
  have h := ((u.end_high.const_mul p.k).const_sub 1).sub u.ratioTerm_high
  rw [sub_zero] at h
  exact h
def limitRate (n : ℝ) (v : Space) :=
    (1+p.q)*v.1.1+(1-p.k*slope u.arc.b)*v.1.2-n*radial (model p) v

theorem boundary_rate (hz : Tendsto z l (𝓝 v)) (hw : v.2=0) (hy : 0≤v.1.2)
    (hh : ∀ᶠ i in l, 0<(z i).2 ∧ 0<(affine (z i)).2) :
    Tendsto (u.dlog n ∘ z) l (𝓝 (u.limitRate n v)) := by
  have h₁ := (continuous_fst.fst.continuousAt.tendsto.comp hz).const_mul (1+p.q)
  have h₂ := weighed u.term_high u.term_bound hz hw hy hh
  have h₃ := (continuous_snd.continuousAt.tendsto.comp hz).const_mul (1-p.A+p.q*off p)
  have h₄ := (((show Continuous (radial (model p)) by unfold radial hom;fun_prop).tendsto _).comp hz).const_mul n
  have hv := (((h₁.add h₂).add h₃).sub h₄)
  rw [hw,mul_zero,add_zero] at hv
  exact hv

theorem rate_le (hs : v∈u.inside) : u.rate n v≤u.dlog n v :=
  sub_le_self _ (div_nonneg (mul_nonneg (mul_nonneg hs.1.le hs.2.1.le) (u.pos hs.2.1).le) hs.2.2.le)

theorem saddle_rates (h : Flight.Weight u.arc n) : u.limitRate n west<0 ∧ u.limitRate n u.arc.b<0 := by
  have hi (v : Space) (hv : v.2=0) : u.limitRate n v=u.arc.limitRate n v := by
    unfold limitRate Flight.limitRate
    rw [u.keq,u.qeq,u.radial_eq hv]
  rw [hi west rfl,hi _ u.arc.north.pole]
  exact u.arc.saddle_rates h

variable {z : ℝ → Space}

theorem inside_cap (h : v∈u.inside) : 0<v.1.2 ∧ v.1.1≤u.tangent (affine v).2*v.1.2+off p*v.2 := by
  obtain ⟨hw,hy,hs⟩ := h
  have hd : 0<dip p := div_pos u.region.g_pos (by linarith [u.region.left])
  have hb : (affine v).1≤u.tangent (affine v).2*(affine v).2+off p := by
    unfold span at hs
    apply le_of_mul_le_mul_right _ hy
    linarith only [hs,hd]
  change v.1.1/v.2≤u.tangent (affine v).2*(v.1.2/v.2)+off p at hb
  rw [div_le_iff₀ hw,add_mul,mul_assoc,div_mul_cancel₀ _ hw.ne'] at hb
  exact ⟨(div_pos_iff_of_pos_right hw).mp hy,hb⟩

theorem limit_cap (hv : v∈closure u.inside) (hw : v.2=0) :
    0≤v.1.2 ∧ v.1.1≤slope u.arc.b*v.1.2 := by
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp hv
  have hh := fun n => u.inside_cap (hz n)
  have hy := ge_of_tendsto (continuous_fst.snd.continuousAt.tendsto.comp ht)
    (Eventually.of_forall fun n => (hh n).1.le)
  have hr := (weighed u.end_high u.tangent_bound ht hw hy
    (Eventually.of_forall (fun n => ⟨(hz n).1,(hz n).2.1⟩))).add
    ((continuous_snd.continuousAt.tendsto.comp ht).const_mul (off p))
  rw [hw,mul_zero,add_zero] at hr
  exact ⟨hy,le_of_tendsto_of_tendsto (continuous_fst.fst.continuousAt.tendsto.comp ht) hr
    (Eventually.of_forall fun n => (hh n).2)⟩

theorem fixed_cap (hv : v∈closure u.inside) (hw : v.2=0) (hd : v∈disk)
    (he : compact (model p) v=0) : v=west ∨ v=u.arc.b := by
  obtain ⟨hy,hr⟩ := u.limit_cap hv hw
  rcases hy.eq_or_lt with e|hy
  · rcases yaxis v hd hw e.symm with he|rfl
    · exact .inl he
    norm_num [east] at hr
  right
  have ha := Affine.angular_zero (p:=v.1) ((congrArg (compact (model p))
    (show (v.1,0)=v from Prod.ext rfl hw.symm)).trans he)
  have hh : p.k*v.1.1^2-v.1.1*v.1.2=p.C*v.1.2^2 := by
    apply mul_left_cancel₀ hy.ne'
    simp [ang,hom,model] at ha
    unfold Params.k;linarith only [ha]
  have hroot : p.k*(slope v)^2-slope v=p.C := by
    unfold slope;field_simp;linarith only [hh]
  have hk : 0<p.k := sub_pos.mpr u.region.right
  obtain ⟨_,hc,hb,_⟩ := u.arc.north.shape (u.keq ▸ hk) u.arc.good.endneg
  rw [←u.keq,←u.ceq] at hc
  rw [←u.keq] at hb
  have hle : slope v≤slope u.arc.b := (div_le_iff₀ hy).mpr hr
  have hneg := mul_le_mul_of_nonneg_left hle hk.le
  have hs : slope u.arc.b=slope v := by
    apply sub_eq_zero.mp
    refine (mul_eq_zero.mp (show (slope u.arc.b-slope v)*(p.k*(slope u.arc.b+slope v)-1)=0 from ?_)).resolve_right ?_
    · linarith only [hc,hroot]
    linarith only [hb,hneg]
  have h₁ : Affine.sq u.arc.b.1=1 := by simpa [Affine.sq,u.arc.north.pole] using u.arc.north.rest.1.1
  have h₂ : Affine.sq v.1=1 := by simpa [Affine.sq,hw] using hd.1
  unfold slope at hs
  rw [div_eq_div_iff u.arc.north.upper.ne' hy.ne'] at hs
  rcases Equator.antipodal h₁ h₂ (show Affine.wedge u.arc.b.1 v.1=0 by unfold Affine.wedge;linarith) with he|he
  · exact Prod.ext he (hw.trans u.arc.north.pole.symm)
  rw [he] at hy
  exact (u.arc.north.upper.not_gt (neg_pos.mp hy)).elim

theorem boundary_end (hf : (Limit.fixed (model p)).Finite) (hz : Solution (model p) z)
    (hc : ∀ t, z t∈closure u.inside) (h₀ : z 0∉u.inside) :
    Tendsto z atTop (𝓝 west) ∨ Tendsto z atTop (𝓝 u.arc.b) := by
  by_cases hp : 0<(z 0).2
  · obtain ⟨s,hs⟩ := (u.leaves hz hp (hc 0) h₀).exists
    exact (hs (hc _)).elim
  have hw : ∀ t, (z t).2=0 := by
    intro t
    apply le_antisymm _ (hz.mem t).2
    by_contra! ht
    by_cases hz' : compact (model p) (z 0)=0
    · rw [hz.const_of_zero hz'] at ht
      exact hp ht
    exact hp ((hz.trajectory hz').height_pos ht 0)
  have he : ∀ v∈Limit.omega z, v.2=0 := Wheel.omega_sub
    (isClosed_eq continuous_snd continuous_const) (Eventually.of_forall hw)
  obtain ⟨a,ha,hz',ht⟩ := Limit.end_eq hz (Limit.equator_end hz hf he)
  have h₁ := isClosed_closure.mem_of_tendsto ht (Eventually.of_forall hc)
  have h₂ : a.2=0 := (isClosed_eq continuous_snd continuous_const).mem_of_tendsto ht (Eventually.of_forall hw)
  rcases u.fixed_cap h₁ h₂ ha hz' with rfl|rfl
  · exact .inl ht
  exact .inr ht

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

theorem final_decay (hf : (Limit.fixed (model p)).Finite) (hw : Flight.Weight u.arc n)
    (x : ℝ → Space) (hx : Solution (model p) x) (hc : ∀ t, x t∈closure u.inside) (h₀ : x 0∉u.inside) :
    ∃ (U : Set Space) (a d : ℝ), IsOpen U ∧ d<0 ∧ 0≤a ∧
      (∀ t, a≤t → x t∈U) ∧ (∀ v∈U, v∈u.inside → u.dlog n v≤d) := by
  obtain ⟨v,hv,hy,ht,hz⟩ : ∃ v : Space, v.2=0 ∧ 0≤v.1.2 ∧ u.limitRate n v<0 ∧ Tendsto x atTop (𝓝 v) := by
    rcases u.boundary_end hf hx hc h₀ with ht|ht
    · exact ⟨west,rfl,le_rfl,(u.saddle_rates hw).1,ht⟩
    exact ⟨u.arc.b,u.arc.north.pole,u.arc.north.upper.le,(u.saddle_rates hw).2,ht⟩
  obtain ⟨U,d,ho,he,hd,hW⟩ := u.decay hv hy ht
  obtain ⟨r,hr⟩ := eventually_atTop.mp (hz.eventually (ho.mem_nhds he))
  exact ⟨U,max 0 r,d,ho,hd,le_max_left _ _,fun t ht => hr t ((le_max_right _ _).trans ht),hW⟩

end Chambers.Bautin.Sky.Fence
