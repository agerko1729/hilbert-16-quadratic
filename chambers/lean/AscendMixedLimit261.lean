import AscendMixedRate261
import AscendMixedWeight261

/-! Limits at the equator of the logarithmic rate, and of
the tangent slope multiplied by the compact ordinate. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Flight
open FourCycles (Params)
variable {p : Params} (u : Flight p) {v : Space} {n : ℝ}
variable {ι : Type*} {l : Filter ι} {z : ι → Space}

theorem term_high : Tendsto u.term atTop (𝓝 (1-p.k*slope u.b)) := by
  have h := ((u.end_high.const_mul p.k).const_sub 1).sub u.ratioTerm_high
  rw [sub_zero] at h
  exact h
theorem term_bound : ∃ C, 0<C ∧ ∀ y, 0<y → |u.term y|≤C :=
  bounded_positive
    (fun _ hy => ((continuousAt_const.sub (continuousAt_const.mul (u.tangent_rate hy).continuousAt)).sub
      (u.ratioTerm_cont hy))) (((u.tangent_low.const_mul p.k).const_sub 1).sub u.ratioTerm_low) u.term_high

theorem grow (hz : Tendsto z l (𝓝 v)) (hw : v.2=0) (hy : 0<v.1.2) (hh : ∀ᶠ i in l, 0<(z i).2) :
    Tendsto (fun i => (affine (z i)).2) l atTop := by
  refine tendsto_atTop.2 fun B => ?_
  have hv := (continuous_fst.snd.continuousAt.tendsto.comp hz).sub
    ((continuous_snd.continuousAt.tendsto.comp hz).const_mul B)
  rw [hw,mul_zero,sub_zero] at hv
  filter_upwards [hh,hv.eventually (lt_mem_nhds hy)] with i hi ht
  exact (le_div_iff₀ hi).mpr (sub_pos.mp ht).le

theorem weighed {F : ℝ → ℝ} {a : ℝ}
    (h : Tendsto F atTop (𝓝 a)) (hb : ∃ C, 0<C ∧ ∀ y, 0<y → |F y|≤C)
    (hz : Tendsto z l (𝓝 v)) (hw : v.2=0) (hy : 0≤v.1.2)
    (hh : ∀ᶠ i in l, 0<(z i).2 ∧ 0<(affine (z i)).2) :
    Tendsto (fun i => F (affine (z i)).2*(z i).1.2) l (𝓝 (a*v.1.2)) := by
  have hv := continuous_fst.snd.continuousAt.tendsto.comp hz
  rcases hy.eq_or_lt with h₀|h₀
  swap;exact (h.comp (grow hz hw h₀ (hh.mono fun _ h => h.1))).mul hv
  rw [←h₀,mul_zero]
  obtain ⟨C,_,hC⟩ := hb
  have h' := hv.abs.const_mul C
  rw [←h₀,abs_zero,mul_zero] at h'
  refine squeeze_zero_norm' ?_ h'
  filter_upwards [hh] with i hi
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right (hC _ hi.2) (abs_nonneg _)

def limitRate (n : ℝ) (v : Space) :=
    (1+p.q)*v.1.1+(1-p.k*slope u.b)*v.1.2-n*radial (model p) v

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

theorem saddle_rates (h : Weight u n) : u.limitRate n west<0 ∧ u.limitRate n u.b<0 := by
  constructor
  · simpa [limitRate,radial,hom,model,west] using h.west
  have he : u.limitRate n u.b=(1+(2*p.q-n)*slope u.b)*u.b.1.2 := by
    unfold limitRate
    rw [u.northern]
    unfold slope Params.k
    have h₂ := u.north.upper.ne'
    field_simp;ring
  rw [he]
  exact mul_neg_of_neg_of_pos h.north u.north.upper

end Chambers.Bautin.Sky.Flight
