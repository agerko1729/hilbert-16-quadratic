import Cluster261

/-! Three consecutive simple turning points. -/
open Filter Set Function
open scoped Topology
noncomputable section
namespace Chambers.Ridge

variable {u : ℝ → ℝ} {a b c : ℝ}

theorem rising {x} (h : u x = 0) (hd : 0 < deriv u x) :
    ∀ᶠ t in 𝓝[>] x, 0 < u t := by
  have he := eventually_nhdsWithin_sign_eq_of_deriv_pos hd h
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht'
  rw [sign_pos (sub_pos.mpr (show x<t from ht'))] at ht
  exact sign_eq_one_iff.mp ht

theorem next_down (hc : Continuous u) (h : ∀ t, u t = 0 → deriv u t ≠ 0)
    (hab : a < b) (ha : ∀ᶠ t in 𝓝[>] a, 0 < u t) (hb : u b < 0) :
    ∃ c ∈ Ioo a b, u c = 0 ∧ deriv u c < 0 ∧ ∀ t ∈ Ioo a c, 0 < u t := by
  obtain ⟨s,hs,hs'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ha
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min hs hab)
  have hd₀ := hs' ⟨hd,hd'.trans_le (min_le_left _ _)⟩
  have hd₁ := hd'.trans_le (min_le_right _ _)
  let S := Icc d b ∩ {t | u t = 0}
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_eq hc continuous_const)
  obtain ⟨v,hv,hv'⟩ := intermediate_value_Ioo' hd₁.le hc.continuousOn ⟨hb,hd₀⟩
  obtain ⟨c,⟨hk,he⟩,hm⟩ := hS.exists_isLeast ⟨v,⟨hv.1.le,hv.2.le⟩,hv'⟩
  have hac := hd.trans_le hk.1
  have hcb := (hm ⟨⟨hv.1.le,hv.2.le⟩,hv'⟩).trans_lt hv.2
  have hr : ∀ t ∈ Ioo a c, 0 < u t := by
    intro t ht
    rcases le_total t d with he'|he'
    · exact hs' ⟨ht.1,he'.trans_lt (hd'.trans_le (min_le_left _ _))⟩
    by_contra! hh
    obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc' he' hc.continuousOn ⟨hh,hd₀.le⟩
    exact (hw.2.trans_lt ht.2).not_ge (hm ⟨⟨hw.1,hw.2.trans (ht.2.le.trans hk.2)⟩,hw'⟩)
  refine ⟨c,⟨hac,hcb⟩,he,?_,hr⟩
  rcases lt_or_gt_of_ne (h c he) with h'|h'
  · exact h'
  have he' := eventually_nhdsWithin_sign_eq_of_deriv_pos h' he
  obtain ⟨t,ht,he'⟩ := ((show ∀ᶠ t in 𝓝[<] c, t ∈ Ioo a c from Ioo_mem_nhdsLT hac).and
    (he'.filter_mono nhdsWithin_le_nhds)).exists
  rw [sign_neg (sub_neg.mpr ht.2)] at he'
  exact ((hr t ht).not_ge (sign_eq_neg_one_iff.mp he').le).elim

theorem next_up (hc : Continuous u) (h : ∀ t, u t = 0 → deriv u t ≠ 0)
    (hab : a < b) (ha : ∀ᶠ t in 𝓝[>] a, u t < 0) (hb : 0 < u b) :
    ∃ c ∈ Ioo a b, u c = 0 ∧ 0 < deriv u c ∧ ∀ t ∈ Ioo a c, u t < 0 := by
  have hh := next_down (u:=fun t => -u t) hc.neg (by simpa using h) hab
    (ha.mono fun t h => neg_pos.mpr h) (neg_neg_of_pos hb)
  simpa using hh

structure Peak (u : ℝ → ℝ) where
  a : ℝ
  b : ℝ
  c : ℝ
  ab : a < b
  bc : b < c
  left : u a = 0
  mid : u b = 0
  right : u c = 0
  pos : ∀ t ∈ Ioo a b, 0 < u t
  neg : ∀ t ∈ Ioo b c, u t < 0
  arrive : ∀ᶠ t in 𝓝[<] a, u t < 0
  depart : ∀ᶠ t in 𝓝[>] c, 0 < u t

theorem has_peak (hc : Continuous u) (h : ∀ t, u t = 0 → deriv u t ≠ 0)
    {p q r s : ℝ} (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hp : u p < 0) (hq : 0 < u q) (hr : u r < 0) (hs : 0 < u s) : Nonempty (Peak u) := by
  have h₀ := (hc.tendsto p).eventually (eventually_lt_nhds hp)
  obtain ⟨a,ha,ha₀,ha',hl⟩ := next_up hc h hpq (h₀.filter_mono nhdsWithin_le_nhds) hq
  obtain ⟨b,hb,hb₀,hb',h₁⟩ := next_down hc h (ha.2.trans hqr) (rising ha₀ ha') hr
  have hb'' : ∀ᶠ t in 𝓝[>] b, u t < 0 := by
    simpa using rising (u:=fun t => -u t) (x:=b) (by simp [hb₀]) (by simpa using hb')
  obtain ⟨c,hd,hd₀,hd',h₂⟩ := next_up hc h (hb.2.trans hrs) hb'' hs
  have h₃ : ∀ᶠ t in 𝓝[<] a, t ∈ Ioo p a := Ioo_mem_nhdsLT ha.1
  exact ⟨⟨a,b,c,hb.1,hd.1,ha₀,hb₀,hd₀,h₁,h₂,h₃.mono hl,rising hd₀ hd'⟩⟩

theorem graph {y : ℝ → ℝ} {lo hi : ℝ} (hh : lo ≤ hi) (hy : Continuous y) (hu : Continuous u)
    (inj : InjOn y (Icc a b)) (im : y '' Icc a b = Icc lo hi) :
    ∃ V : ℝ → ℝ, Continuous V ∧ ∀ t ∈ Icc a b, V (y t) = u t := by
  let e : Icc a b ≃ Icc lo hi := (Equiv.Set.imageOfInjOn y _ inj).trans (Equiv.subtypeEquivRight (fun t => by rw [im]))
  have he : Continuous e := (hy.comp continuous_subtype_val).subtype_mk _
  let E := he.homeoOfEquivCompactToT2
  refine ⟨fun s => u (E.symm (projIcc lo hi hh s)),
    hu.comp (continuous_subtype_val.comp (E.symm.continuous.comp continuous_projIcc)),?_⟩
  intro t ht
  have hm : y t ∈ Icc lo hi := im ▸ mem_image_of_mem y ht
  dsimp only
  rw [projIcc_of_mem hh hm]
  change u (E.symm (E ⟨t,ht⟩)) = u t
  rw [E.symm_apply_apply]

end Chambers.Ridge
