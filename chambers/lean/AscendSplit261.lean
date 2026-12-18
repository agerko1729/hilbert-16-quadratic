import FourCycles.Restoration

/-! Reflect the physical displacement and the second parameter.
This makes the splitting theorem apply to a source with increasing
pressure ratio and negative cubic response. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles.Restoration

abbrev Param := ℝ × ℝ
abbrev Var := ℝ × Param
def mirror (v : Param) := (v.1,-v.2)
@[simp] theorem mirror_zero : mirror 0=0 := by simp [mirror]
def mirrorMap : Var →L[ℝ] Var :=
  (ContinuousLinearMap.fst ℝ ℝ Param).prod
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))).comp
      (ContinuousLinearMap.snd ℝ ℝ Param))
theorem mirror_apply (v : Var) : mirrorMap v=(v.1,mirror v.2) := rfl
def mirrored (D : Family) (v : Var) := -D (mirrorMap v)
variable {D : Family} {r L R : ℝ}
theorem mirror_slice (p : Param) : slice (mirrored D) p= -slice D (mirror p) := rfl
@[simp] theorem mirror_eval (p : Param) (x : ℝ) : slice (mirrored D) p x= -slice D (mirror p) x := rfl
theorem smooth_mirror (h : ContDiffAt ℝ 3 D (r,0)) : ContDiffAt ℝ 3 (mirrored D) (r,0) := by
  have hs : ContDiffAt ℝ 3 D (mirrorMap (r,0)) := by simpa [mirror_apply]
  exact (hs.comp (r,0) mirrorMap.contDiff.contDiffAt).neg
theorem mirror_cols (h : DifferentiableAt ℝ D (r,0)) :
    Da (mirrored D) r= -Da D r ∧ Db (mirrored D) r=Db D r := by
  have hs : HasFDerivAt D (fderiv ℝ D (r,0)) (mirrorMap (r,0)) := by
    simpa [mirror_apply] using h.hasFDerivAt
  have hd := (hs.comp (r,0) mirrorMap.hasFDerivAt).neg
  change HasFDerivAt (mirrored D) _ (r,0) at hd
  have he : mirrorMap (0,0,1)= -(0,0,1) := by simp [mirror_apply,mirror]
  have hf : mirrorMap (0,1,0)=(0,1,0) := by simp [mirror_apply,mirror]
  simp only [Da,Db,hd.fderiv,neg_apply,ContinuousLinearMap.comp_apply,he,hf,map_neg,neg_neg,and_self]
theorem mirror_ratio (h : DifferentiableAt ℝ D (r,0)) :
    ratio (mirrored D) r= -ratio D r := by
  simp [ratio,(mirror_cols h).1,(mirror_cols h).2,neg_div]

theorem split_source (smooth : ∀ r∈Icc L R, ContDiffAt ℝ 3 D (r,0))
    (left : 0<slice D 0 L) (right : slice D 0 R≠0)
    (multiple : FourCountingMultiplicity (slice D 0) L R)
    (pos : ∀ r, Neutral (slice D 0) L R r → 0 < Db D r)
    (order : ∀ x y, Neutral (slice D 0) L R x → Neutral (slice D 0) L R y →
      x < y → ratio D x < ratio D y)
    (rise : ∀ x, Triple (slice D 0) L R x → 0 < deriv (ratio D) x)
    (cubic : ∀ x, Triple (slice D 0) L R x → iteratedDeriv 3 (slice D 0) x < 0) :
    ∃ᶠ p in 𝓝 (0:Param), FourSimple (slice D p) L R := by
  have diff (r : ℝ) (hr : r∈Ioo L R) : DifferentiableAt ℝ D (r,0) :=
    (smooth r (Ioo_subset_Icc_self hr)).differentiableAt (by norm_num)
  have neut (r : ℝ) : Neutral (slice (mirrored D) 0) L R r ↔ Neutral (slice D 0) L R r := by
    simp [mirror_slice,Neutral,ZeroAt]
  have trip (r : ℝ) : Triple (slice (mirrored D) 0) L R r ↔ Triple (slice D 0) L R r := by
    simp [mirror_slice,Triple,Neutral,ZeroAt,iteratedDeriv_neg]
  have h : SplittingData (mirrored D) L R := by
    refine ⟨fun r hr => smooth_mirror (smooth r hr),by simpa [mirror_slice],by simpa [mirror_slice],?_,?_,?_,?_⟩
    · simpa [FourCountingMultiplicity,mirror_slice,Triple,Neutral,ZeroAt,iteratedDeriv_neg] using multiple
    · intro r hr
      rw [(mirror_cols (diff r hr.1.1)).2]
      exact pos r ((neut _).mp hr)
    · intro x y hx hy hxy
      rw [mirror_ratio (diff x hx.1.1),mirror_ratio (diff y hy.1.1)]
      exact neg_lt_neg (order x y ((neut _).mp hx) ((neut _).mp hy) hxy)
    intro x hx _
    have he : ratio (mirrored D) =ᶠ[𝓝 x] -ratio D := by
      filter_upwards [isOpen_Ioo.mem_nhds hx.1.1.1] with y hy
      exact mirror_ratio (diff y hy)
    rw [he.deriv_eq]
    simpa using rise _ ((trip _).mp hx)
  rcases split h with ⟨x,hx,h₀,h₁,h₂,h₃⟩ | ha
  · have ht := cubic x ((trip _).mp ⟨⟨⟨hx,h₀⟩,h₁⟩,h₂⟩)
    simp [mirror_slice,iteratedDeriv_neg] at h₃
    exact (ht.not_ge h₃).elim
  have hm : Tendsto mirror (𝓝 0) (𝓝 0) := by
    have hc : Continuous mirror := by unfold mirror; fun_prop
    simpa using hc.tendsto 0
  apply frequently_iff.mpr
  intro V hV
  obtain ⟨p,⟨_,hp⟩,hv⟩ := (ha.and_eventually (hm.eventually hV)).exists
  exact ⟨mirror p,hv,by simpa [mirror_slice,FourSimple] using hp⟩

end Chambers.Ascend
