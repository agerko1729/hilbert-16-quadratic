import SctCutEnergy261

/-! Guards avoid a whole neighborhood of a weak
    attractor. This holds uniformly on the weak
    section if its first coefficient is nonzero. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Cut
open Wheel
variable {P : Base} {x : Plane} {δ : ℝ} {K : Set Plane}

def cool (P : Base) (x : Plane) := ‖x‖^2/2<energy P x ∧ energy P x<3*‖x‖^2 ∧ cooling P x<0

theorem sq_range (hx : x∈Metric.sphere (0:Plane) 1) : 1≤Affine.sq x ∧ Affine.sq x≤2 := by
  have he : ‖x‖=(1:ℝ):= by simpa using hx
  change max |x.1| |x.2|=1 at he
  obtain ⟨ha,hb⟩:=max_le_iff.mp he.le
  unfold Affine.sq
  have h₁:=sq_abs x.1;have h₂:=sq_abs x.2
  constructor
  · rcases le_total |x.1| |x.2| with h|h
    · rw [max_eq_right h] at he;rw [he] at h₂
      linarith only [h₂,sq_nonneg x.1]
    rw [max_eq_left h] at he;rw [he] at h₁
    linarith only [h₁,sq_nonneg x.2]
  linarith only [h₁,h₂,pow_le_pow_left₀ (abs_nonneg _) ha 2,pow_le_pow_left₀ (abs_nonneg _) hb 2]

theorem cool_local (h : P.first<0) : ∃ δ∈Ioo (0:ℝ) 1,
    ∀ᶠ Q in 𝓝 P,∀ x : Plane,x≠0 → ‖x‖≤δ → cool Q x := by
  have hv : ∀ᶠ u in 𝓝 (P,(0:ℝ)),∀ x∈Metric.sphere (0:Plane) 1,
      1/2<normalized (u,x) ∧ normalized (u,x)<3 ∧ normalized' (u,x)<0 := by
    apply (isCompact_sphere ..).eventually_forall_of_forall_eventually
    intro x hx
    apply ((isOpen_lt continuous_const cnormal).inter
      ((isOpen_lt cnormal continuous_const).inter (isOpen_lt cnormal' continuous_const))).eventually_mem
    obtain ⟨ha,hb⟩:=sq_range hx
    have hn : q₂ P <0 := div_neg_of_neg_of_pos h (by norm_num)
    change 1/2<normalized ((P,0),x) ∧ normalized ((P,0),x)<3 ∧ normalized' ((P,0),x)<0
    simp only [normalized,normalized',zero_mul,add_zero,zero_pow (by decide : 2≠0)]
    exact ⟨by linarith only [ha],by linarith only [hb],mul_neg_of_neg_of_pos hn (pow_pos (zero_lt_one.trans_le ha) 2)⟩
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
  unfold cool; rw [h₁,h₂]
  exact ⟨by linarith only [mul_lt_mul_of_pos_left hv (pow_pos ht 2)],
    by linarith only [mul_lt_mul_of_pos_left hh (pow_pos ht 2)],mul_neg_of_pos_of_neg (pow_pos ht 4) ha⟩

theorem cool_avoid (h : ∀ x : Plane,x≠0 → ‖x‖≤δ → cool P x) (hd : δ∈Ioo (0:ℝ) 1)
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
  exact (mul_neg_of_pos_of_neg hk' he.2.2).ne hh

theorem cool_rim (h : P.first<0) : ∃ δ>0,∀ᶠ Q in 𝓝 P,SecWeak.Gap Q.a Q.b (-Q.h) →
    ∀ K, Guard Q.W K → ∀ p∈rim K,δ<‖p‖ := by
  obtain ⟨δ,hd,h⟩:=cool_local h
  exact ⟨δ/4,by linarith only [hd.1],h.mono fun _ h hg K hk p hp=>cool_avoid h hd hg hk hp⟩
end Chambers.Sct.Cut