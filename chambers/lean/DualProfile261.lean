import Dual261

/-! Counting hyperbolic equilibria after giving opposite traces to
two different weak foci. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Hopf
variable {f : Coeff} {p q : Plane} {d : ℝ}

theorem Dual.swap (h : Dual f p q) : Dual f q p :=
  ⟨h.distinct.symm,h.simple,h.infinite,h.nocircuit,h.no_orbit,fun a hx hd ht => (h.only a hx hd ht).symm⟩

def signed (f : Coeff) (d : ℝ) := {p ∈ zeros f | 0 < det f p ∧ 0 < tr f p*d}

theorem Dual.count (h : Dual f p q) (hz : vel f p = 0) (ht : tr f p = 0)
    (hd : 0 < det f p) (hu : tr f q = 0) (hn : d ≠ 0) :
    ∀ᶠ g in 𝓝 f, vel g p = 0 → vel g q = 0 → 0 < tr g p*d → tr g q*d < 0 →
      (signed g d).ncard = (signed f d).ncard + 1 := by
  have hl := leading_of_good_infinity h.infinite
  have hfin := Zeros.finite hl h.simple
  obtain ⟨b,hb,hbij⟩ := Zeros.exists_bijections hl h.simple
  have hk (r) (hr : r ∈ zeros f) : ∀ᶠ g in 𝓝 f, vel g p = 0 → vel g q = 0 →
      0 < tr g p*d → tr g q*d < 0 → (b r g ∈ signed g d ↔ r ∈ insert p (signed f d)) := by
    have hh := hb r hr
    have ht' : Tendsto (fun g => (g,b r g)) (𝓝 f) (𝓝 (f,r)) := by
      simpa only [id_eq,hh.start] using (continuousAt_id.prodMk hh.continuous).tendsto
    have heq : ∀ᶠ g in 𝓝 f, vel g r = 0 → b r g = r :=
      (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hh.unique
    have hd' := Zeros.det_continuous.continuousAt (x:=(f,r))
    by_cases h₁ : r = p
    · subst r
      filter_upwards [heq,ht'.eventually (hd'.eventually_const_lt hd)] with g he ha hp _ hm _
      change 0 < det g (b p g) at ha
      rw [he hp] at ha ⊢
      exact iff_of_true ⟨hp,ha,hm⟩ (mem_insert _ _)
    by_cases h₂ : r = q
    · subst r
      filter_upwards [heq] with g he _ hq _ hm
      rw [he hq]
      simp [signed,h₁,hu,hm.not_gt]
    rcases lt_or_gt_of_ne (h.simple _ hr) with ha|ha
    · filter_upwards [ht'.eventually (hd'.eventually_lt_const ha)] with g he _ _ _ _
      change det g (b r g) < 0 at he
      simp [signed,ha.not_gt,he.not_gt,h₁]
    have hm : tr f r ≠ 0 := fun he => (h.only _ hr ha he).elim h₁ h₂
    have hs : ContinuousAt (fun w : Coeff × Plane => tr w.1 w.2*d) (f,r) :=
      Zeros.tr_continuous.continuousAt.mul continuousAt_const
    rcases lt_or_gt_of_ne (mul_ne_zero hm hn) with hc|hc
    · filter_upwards [ht'.eventually (hs.eventually_lt_const hc)] with g he _ _ _ _
      change tr g (b r g)*d < 0 at he
      simp [signed,hc.not_gt,he.not_gt,h₁]
    filter_upwards [hbij,ht'.eventually (hd'.eventually_const_lt ha),
      ht'.eventually (hs.eventually_const_lt hc)] with g he heD heT _ _ _ _
    exact iff_of_true ⟨he.1 hr,heD,heT⟩ (mem_insert_of_mem _ ⟨hr,ha,hc⟩)
  filter_upwards [hbij,hfin.eventually_all.mpr hk] with g hg hh hp hq ha hb
  have hsub : insert p (signed f d) ⊆ zeros f := insert_subset hz (fun _ h => h.1)
  have hbij : BijOn (fun r => b r g) (insert p (signed f d)) (signed g d) := by
    refine ⟨fun r hr => (hh r (hsub hr) hp hq ha hb).2 hr,hg.2.1.mono hsub,?_⟩
    intro r hr
    obtain ⟨u,hu,rfl⟩ := hg.2.2 hr.1
    exact ⟨u,(hh _ hu hp hq ha hb).1 hr,rfl⟩
  rw [← hbij.ncard_eq,ncard_insert_of_notMem (by simp [signed,ht]) (hfin.subset fun _ h => h.1)]

def twoLift (f : Coeff) : Profile :=
  (angularTag f,(Zeros.saddles f).ncard,(Zeros.sources f).ncard+1,(Zeros.sinks f).ncard+1)

theorem Dual.profile (h : Dual f p q) (hz : vel f p = 0) (ht : tr f p = 0) (hd : 0 < det f p)
    (hz' : vel f q = 0) (ht' : tr f q = 0) (hd' : 0 < det f q) :
    ∀ᶠ g in 𝓝 f, vel g p = 0 → vel g q = 0 → 0 < tr g p → tr g q < 0 →
      Chambers.profile g = twoLift f := by
  have h₁ := h.count hz ht hd ht' (by norm_num : (1:ℝ) ≠ 0)
  have h₂ := h.swap.count hz' ht' hd' ht (by norm_num : (-1:ℝ) ≠ 0)
  have h₃ := Zeros.saddles_persist (leading_of_good_infinity h.infinite) h.simple
  filter_upwards [h₁,h₂,h₃,angular_persists h.infinite] with g h₁ h₂ h₃ h₄ hp hq ha hb
  have hs : (Zeros.sources g).ncard = (Zeros.sources f).ncard+1 := by
    simpa only [signed,mul_one,Zeros.sources] using h₁ hp hq (by rwa [mul_one]) (by rwa [mul_one])
  have ht : (Zeros.sinks g).ncard = (Zeros.sinks f).ncard+1 := by
    simpa only [signed,mul_neg_one,neg_pos,Zeros.sinks] using h₂ hq hp
      (by rwa [mul_neg_one,neg_pos]) (by rwa [mul_neg_one,neg_neg_iff_pos])
  exact Prod.ext h₄ (Prod.ext h₃ (Prod.ext hs ht))

end Chambers.Hopf
