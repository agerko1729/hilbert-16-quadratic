import AscendColumns261

/-! Strict increase of two scalar controls in a single affine
motion, uniformly for close initial data. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend
open Motion
variable {D H : Point → ℝ} {x v : Point}

def glide (v : Point) (z : Point × ℝ) := z.1+z.2 • v
@[simp] theorem stationary (v x : Point) : glide v (x,0)=x := by simp [glide]
theorem glide_reg (v : Point) : ContDiff ℝ ω (glide v) := by unfold glide;fun_prop
theorem glide_D (v : Point) (hd : DifferentiableAt ℝ D x) :
    deriv (fun t => D (glide v (x,t))) 0 = col D v x := by
  have hu : HasDerivAt (fun t => glide v (x,t)) v 0 := by
    simpa [glide] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  exact (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hu (stationary v x).symm).deriv

theorem go_up (h : AnalyticAt ℝ D x) (hv : 0<col D v x) :
    ∀ᶠ z in 𝓝 (x,(0:ℝ)), 0<z.2 → D z.1<D (glide v z) := by
  let G := D ∘ glide v
  have hc : AnalyticAt ℝ G (x,0) := by
    have hh : AnalyticAt ℝ D (glide v (x,0)) := by simpa
    exact hh.comp (glide_reg v).contDiffAt.analyticAt
  obtain ⟨T,hT,hs⟩ := duration (spread hc ((glide_D v h.differentiableAt).symm ▸ hv))
  filter_upwards [continuousAt_fst.eventually hs,
    continuousAt_snd.eventually_mem (Iio_mem_nhds hT)] with z hs ht ht'
  have ha : StrictMonoOn (fun t => G (z.1,t)) (Icc 0 T) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t hh => (differentiableAt_of_deriv_ne_zero (hs t hh).ne').continuousAt.continuousWithinAt)
      (fun t hh => hs t (interior_subset hh))
  have hj := ha ⟨le_rfl,hT.le⟩ ⟨ht'.le,ht.le⟩ ht'
  simpa only [G,Function.comp_apply,stationary,Prod.mk.eta] using hj

theorem both_up (y : Point) (hb : col H bias x=1) (hr : col H rad x=0)
    (hg : 0≤col D rad x) (hz : col D rad x=0 → 0<col D bias x) :
    ∃ v : Point, v.2.1=y.2.1 ∧ v.2.2.1=y.2.2.1 ∧ 0<col H v x ∧ 0<col D v x := by
  have hs : ∃ b c : ℝ, 0<col H y x+b ∧ 0<col D y x+b*col D bias x+c*col D rad x := by
    rcases hg.eq_or_lt with hh|hh
    · obtain ⟨b,h₁,h₂⟩ := exists_gt (max (-col H y x) (-col D y x / col D bias x)) |>.imp
        (fun _ ht => max_lt_iff.mp ht)
      have hu := (div_lt_iff₀ (hz hh.symm)).mp h₂
      exact ⟨b,0,by linarith,by linarith⟩
    let b := 1-col H y x
    refine ⟨b,(1-col D y x-b*col D bias x)/col D rad x,by dsimp [b];linarith,?_⟩
    rw [div_mul_cancel₀ _ hh.ne']
    linarith
  obtain ⟨b,c,h₁,h₂⟩ := hs
  refine ⟨y+b • bias+c • rad,by simp [bias,rad],by simp [bias,rad],?_,?_⟩
  · unfold col at *
    simpa only [map_add,map_smul,smul_eq_mul,hb,hr,mul_one,mul_zero,add_zero] using h₁
  simpa only [col,map_add,map_smul,smul_eq_mul] using h₂

end Chambers.Ascend
