import AscendPressWeight261
import AscendRailWest261

/-! A bounded strict comparison cannot have the same
initial and terminal angular behavior as a connection. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Press

theorem stop {d b Q : ℝ → ℝ} {B : ℝ} (hd : ∀ y, 0<y → DifferentiableAt ℝ d y)
    (hb : ∀ y,0<y → -B≤d y) (hh : Tendsto d atTop (𝓝 0)) (hq : ∀ y,0<y → 0<Q y)
    (he : ∀ y,0<y → d y*b y<deriv d y*(y*Q y))
    (h₁ : ∃ c,0<c ∧ ∀ᶠ y in 𝓝[>] 0, b y< -c*Q y)
    (h₂ : ∀ᶠ y in atTop, 0<b y) : False := by
  have ha {a t} (ha : 0<a) (ht : a<t) (hd' : 0≤d a) : 0<d t := by
    apply FourCycles.Excursion.upcross ht (fun t ht => hd t (ha.trans_le ht.1)) _ hd'
    intro y hy hz
    have h := ha.trans_le hy.1
    have hv := he y h
    rw [hz,zero_mul] at hv
    exact pos_of_mul_pos_left hv (mul_pos h (hq y h)).le
  have neg (y : ℝ) (hy : 0<y) : d y<0 := by
    by_contra! hn
    obtain ⟨b₀,hb⟩ := eventually_atTop.1 h₂
    obtain ⟨a,ha'⟩ := exists_gt (max b₀ y)
    obtain ⟨h₀,h₁⟩ := max_lt_iff.mp ha'
    have dm : MonotoneOn d (Ici a) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      · exact fun u hu => (hd _ ((hy.trans h₁).trans_le hu)).continuousAt.continuousWithinAt
      · exact fun u hu => (hd _ ((hy.trans h₁).trans_le (interior_subset hu))).differentiableWithinAt
      intro u hu
      have ht : a≤u := interior_subset hu
      have hs := hy.trans (h₁.trans_le ht)
      have hv := (mul_pos (ha hy (h₁.trans_le ht) hn) (hb u (h₀.le.trans ht))).trans (he u hs)
      exact (pos_of_mul_pos_left hv (mul_pos hs (hq _ hs)).le).le
    exact (ha hy h₁ hn).not_ge (ge_of_tendsto hh
      ((eventually_ge_atTop a).mono (fun t ht => dm (mem_Ici.mpr le_rfl) ht ht)))
  obtain ⟨c,hc,hh⟩ := h₁
  obtain ⟨a,ha,hb'⟩ := (nhdsGT_basis 0).eventually_iff.mp hh
  obtain ⟨t,ht,hlt⟩ := exists_between ha
  let S := Ioc 0 t
  have hv (y : ℝ) (hy : y∈S) : -d y*c<deriv d y*y := by
    have hw := (mul_lt_mul_of_neg_left (hb' ⟨hy.1,hy.2.trans_lt hlt⟩) (neg y hy.1)).trans (he y hy.1)
    exact lt_of_mul_lt_mul_right (by linarith only [hw]) (hq y hy.1).le
  have dm : MonotoneOn d S := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
    · exact fun _ h => (hd _ h.1).continuousAt.continuousWithinAt
    · exact fun _ h => (hd _ (interior_subset h).1).differentiableWithinAt
    intro y hy
    have hy := interior_subset hy
    have hh := (mul_pos (neg_pos.mpr (neg y hy.1)) hc).trans (hv y hy)
    exact (pos_of_mul_pos_left hh hy.1.le).le
  let C := -d t*c
  have hC : 0<C := mul_pos (neg_pos.mpr (neg t ht)) hc
  let f := fun y => d y-C*Real.log y
  have dF (y : ℝ) (hy : y∈S) : HasDerivAt f (deriv d y-C*y⁻¹) y :=
    (hd y hy.1).hasDerivAt.fun_sub ((Real.hasDerivAt_log hy.1.ne').const_mul _)
  have fm : MonotoneOn f S := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
    · exact fun _ h => (dF _ h).continuousAt.continuousWithinAt
    · exact fun _ h => (dF _ (interior_subset h)).differentiableAt.differentiableWithinAt
    intro y hy
    have hy := interior_subset hy
    rw [(dF _ hy).deriv,sub_nonneg,←div_eq_mul_inv,div_le_iff₀ hy.1]
    exact (mul_le_mul_of_nonneg_right (neg_le_neg (dm hy ⟨ht,le_rfl⟩ hy.2)) hc.le).trans (hv y hy).le
  obtain ⟨y,hy,hv⟩ := ((show ∀ᶠ y in 𝓝[>] 0,y∈Ioo 0 t from Ioo_mem_nhdsGT ht).and
    (Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot ((-B-f t)/C)))).exists
  have hf := fm ⟨hy.1,hy.2.le⟩ ⟨ht,le_rfl⟩ hy.2.le
  change d y-C*Real.log y≤f t at hf
  linarith only [hf,hb y hy.1,(lt_div_iff₀ hC).mp hv]

end Chambers.Bautin.Sky.Press