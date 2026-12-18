import SctJetWide261

/-! The annular restriction for guards also holds at
    a weak mark with positive first coefficient. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Cut
open Wheel
variable {P E : Base} {x : Plane} {δ : ℝ} {K : Set Plane}
def hot (P : Base) (x : Plane) := ‖x‖^2/2<energy P x ∧ energy P x<3*‖x‖^2 ∧ 0<cooling P x

theorem hot_local (h : 0<P.first) : ∃ δ∈Ioo (0:ℝ) 1,
    ∀ᶠ Q in 𝓝 P,∀ x : Plane,x≠0 → ‖x‖≤δ → hot Q x := by
  have hv : ∀ᶠ u in 𝓝 (P,(0:ℝ)),∀ x∈Metric.sphere (0:Plane) 1,
      1/2<normalized (u,x) ∧ normalized (u,x)<3 ∧ 0<normalized' (u,x) := by
    apply (isCompact_sphere ..).eventually_forall_of_forall_eventually
    intro x hx
    apply ((isOpen_lt continuous_const cnormal).inter
      ((isOpen_lt cnormal continuous_const).inter (isOpen_lt continuous_const cnormal'))).eventually_mem
    obtain ⟨ha,hb⟩:=sq_range hx
    have hn : 0<q₂ P := div_pos h (by norm_num)
    change 1/2<normalized ((P,0),x) ∧ normalized ((P,0),x)<3 ∧ 0<normalized' ((P,0),x)
    simp only [normalized,normalized',zero_mul,add_zero,zero_pow (by decide : 2≠0)]
    exact ⟨by linarith only [ha],by linarith only [hb],mul_pos hn (pow_pos (zero_lt_one.trans_le ha) 2)⟩
  obtain ⟨r,hr,hv⟩:=Metric.eventually_nhds_iff.mp hv
  obtain ⟨δ,hd,hδ⟩:=exists_between (lt_min hr zero_lt_one)
  refine ⟨δ,⟨hd,hδ.trans_le (min_le_right ..)⟩,?_⟩
  filter_upwards [Metric.ball_mem_nhds P hr] with Q hQ x hx hδ'
  obtain ⟨u,hu,he⟩:=repr hx
  have hm : dist (Q,‖x‖) (P,(0:ℝ))<r := by
    rw [Prod.dist_eq,dist_zero_right,Real.norm_eq_abs,abs_norm]
    exact max_lt hQ (hδ'.trans_lt (hδ.trans_le (min_le_left ..)))
  obtain ⟨hv,hh,ha⟩:=hv hm u hu
  have h₁:=normalized_eq Q u ‖x‖
  have h₂:=normalized'_eq Q u ‖x‖
  rw [he] at h₁ h₂
  have ht:=norm_pos_iff.mpr hx
  unfold hot; rw [h₁,h₂]
  exact ⟨by linarith only [mul_lt_mul_of_pos_left hv (pow_pos ht 2)],
    by linarith only [mul_lt_mul_of_pos_left hh (pow_pos ht 2)],mul_pos (pow_pos ht 4) ha⟩

theorem hot_avoid (h : ∀ x : Plane,x≠0 → ‖x‖≤δ → hot P x) (hd : δ∈Ioo (0:ℝ) 1)
    (hg : SecWeak.Gap P.a P.b (-P.h)) (hk : Guard P.W K) (hx : x∈rim K) : δ/4<‖x‖ := by
  by_contra! hv
  have ht : ‖x‖≤δ:=by linarith only [hv,hd.1]
  let S := rim K ∩ {x | ‖x‖≤δ}
  have hS : IsCompact S := hk.compact_rim.inter_right (isClosed_le continuous_norm continuous_const)
  obtain ⟨p,⟨hp,hb⟩,hm⟩:=hS.exists_isMinOn ⟨x,hx,ht⟩ (cenergy P).continuousOn
  have hn:=hk.nonzero hp.1
  have he:=h _ hn hb
  have hh : ‖p‖<δ := by
    by_contra! hl
    have hu:=h x (hk.nonzero hx.1) ht
    have hl' : energy P p ≤ energy P x:=hm ⟨hx,ht⟩
    linarith only [he.1,hl',hu.2.1,pow_le_pow_left₀ (norm_nonneg _) hv 2,
      pow_le_pow_left₀ hd.1.le hl 2,sq_nonneg δ]
  have hz : vel P.W p≠0 := by
    intro he
    rw [hg.solve hn he] at hh
    have h₁ : ‖((1,0):Plane)‖=(1:ℝ) := by simp
    rw [h₁] at hh
    exact hh.not_ge hd.2.le
  let B : Wheel.Face:= ⟨p,hn⟩
  have hstart : B.boundary hk 0=p:=B.boundary_start hk hp
  have hs : IsLocalMin (energy P ∘ B.boundary hk) 0 := by
    have hv : ‖B.boundary hk 0‖<δ:=by rwa [hstart]
    filter_upwards [(B.continuous_boundary hk).norm.continuousAt.eventually_lt_const hv] with t ht
    rw [comp_apply,comp_apply,hstart]
    exact hm ⟨B.mem hk _,ht.le⟩
  obtain ⟨k,hk',hD⟩:=B.boundary_d hk 0 (hstart.symm ▸ (hk.moving hp).resolve_right hz)
  have hh:=hs.hasDerivAt_eq_zero (cool_rate P hD)
  rw [hstart] at hh
  exact (mul_pos hk' he.2.2).ne' hh

theorem hot_rim (h : 0<P.first) : ∃ δ>0,∀ᶠ Q in 𝓝 P,SecWeak.Gap Q.a Q.b (-Q.h) →
    ∀ K, Guard Q.W K → ∀ p∈rim K,δ<‖p‖ := by
  obtain ⟨δ,hd,h⟩:=hot_local h
  exact ⟨δ/4,by linarith only [hd.1],h.mono fun _ h hg K hk p hp=>hot_avoid h hd hg hk hp⟩
theorem of_hot_jets (hf : 0<P.first) (h : ∀ δ>0,∃ V,vertical P (V (1,0)) ∧
    ContDiffAt ℝ 1 V (1,0) ∧ ∀ x∈validRim P δ, checked P E V x) : robust P E := by
  obtain ⟨δ,hd,h₁⟩:=hot_rim hf
  obtain ⟨V,hv,hh,hx⟩:=h _ hd
  have he : ∀ᶠ z : Base×Base in 𝓝 (P,E),∀ x∈Metric.closedBall (0:Plane) 1,
      x∈validRim z.1 δ → checked z.1 z.2 V x := by
    apply (isCompact_closedBall ..).eventually_forall_of_forall_eventually
    intro x _
    by_cases hn : x∈validRim P δ
    · exact (at_jet (hx _ hn)).mono fun _ h _ => h
    have hc : IsClosed {z : (Base×Base)×Plane|z.2∈validRim z.1.1 δ} :=
      closed_validRim.preimage (continuous_fst.fst.prodMk continuous_snd)
    filter_upwards [hc.isOpen_compl.eventually_mem hn] with p hp he
    exact (hp he).elim
  have hc : Continuous (fun z : Base×Base=>(z.1,V (1,0))) := continuous_fst.prodMk continuous_const
  filter_upwards [he,(hc.tendsto _).eventually (open_vertical.eventually_mem hv),
    (continuous_fst.tendsto (P,E)).eventually h₁] with z he hv hs hg
  refine ⟨V,hv,hh,fun K hk x hx=>?_⟩
  have ht := radius hg hk hx
  have hu : ‖x‖≤1 := by
    unfold Affine.sq at ht
    change max |x.1| |x.2|≤1
    refine max_le (abs_le.mpr ⟨?_,?_⟩) (abs_le.mpr ⟨?_,?_⟩) <;>
      nlinarith only [ht,sq_nonneg x.1,sq_nonneg x.2]
  exact he x (by simpa using hu) ⟨allowed hg hk (Guard.rim_closure hx),hu,(hs hg K hk x hx).le⟩

end Chambers.Sct.Cut