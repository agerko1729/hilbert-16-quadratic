import AscendFenceStop261
import AscendFencePress261

/-! Retain the value of a middle root in the fixed-ordinate
plane, increase e and decrease j. Except at a cubic
contact the section radius is free to improve the slope. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open Motion
variable {D : Point → ℝ} {x : Point}

structure Shearing (D : Point → ℝ) (x : Point) where
  path : Point × ℝ → Point
  smooth : AnalyticAt ℝ path (x,0)
  begins : ∀ᶠ w in 𝓝 x, path (w,0)=w
  level : ∀ᶠ z in 𝓝 (x,(0:ℝ)), D (path z)=D z.1
  opens : ∀ᶠ z in 𝓝 (x,(0:ℝ)), 0<z.2 → 0≤col D rad z.1 → 0<col D rad (path z)
  forces : ∀ᶠ z in 𝓝 (x,(0:ℝ)), 0<z.2 → tiltTo z.1.2 (path z).2

theorem Shearing.origin (g : Shearing D x) : g.path (x,0)=x := g.begins.self_of_nhds

theorem shearing (h : AnalyticAt ℝ D x) (hx : 0≤col D rad x)
    (hc : col D rad x=0 → 0<col D bias x ∧ 0<col D shear x ∧
      (Q D x rad rad=0 → 0<Q D x rad shear * col D bias x - col D shear x * Q D x rad bias)) :
    Nonempty (Shearing D x) := by
  rcases hx.eq_or_lt with h₀|h₀
  swap
  · obtain ⟨g⟩ := fix h (shear-bias) rad h₀.ne'
    refine ⟨⟨g.path,g.smooth,g.begins,g.level,?_,?_⟩⟩
    · have hv := (col_reg h rad).continuousAt.eventually_mem (Ioi_mem_nhds h₀)
      rw [←g.origin] at hv
      filter_upwards [g.smooth.continuousAt.eventually hv] with z hz _ _
      exact hz
    apply Eventually.of_forall
    intro z ht
    simp [tiltTo,Fix.path,travel,bias,rad,shear,ht]
  obtain ⟨hb,he,hq⟩ := hc h₀.symm
  obtain ⟨c,g,hg⟩ := increase h h₀.symm hb hq
  have ha : AnalyticAt ℝ (col D rad ∘ g.path) (x,0) := by
    have hu : AnalyticAt ℝ (col D rad) (g.path (x,0)) := by rw [g.origin];exact col_reg h rad
    exact hu.comp g.smooth
  have hv : col D (shear+c • rad) x=col D shear x := by
    unfold col at h₀ ⊢
    rw [map_add,map_smul,←h₀,smul_zero,add_zero]
  let J := fun z => -(g.path z).2.2.2
  have hJ : AnalyticAt ℝ J (x,0) :=
    (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp g.smooth))).neg
  have ht : 0<deriv (fun t => J (x,t)) 0 := by
    have hD : HasDerivAt (fun t => (g.path (x,t)).2.2.2)
        (shear+c • rad-(col D (shear+c • rad) x/col D bias x) • bias).2.2.2 0 :=
        (g.velocity h hb.ne').snd.snd.snd
    have hd := hD.fun_neg.deriv
    rw [hv] at hd
    change 0<deriv (fun t => -(g.path (x,t)).2.2.2) 0
    rw [hd]
    simpa [bias,shear,rad] using div_pos he hb
  refine ⟨⟨g.path,g.smooth,g.begins,g.level,?_,?_⟩⟩
  · filter_upwards [strict_step ha hg,continuousAt_fst.eventually g.begins] with z hz hb ht hs
    have hu := hz ht
    simp only [Function.comp_apply,hb] at hu
    exact hs.trans_lt hu
  filter_upwards [strict_step hJ ht,continuousAt_fst.eventually g.begins] with z hz hb ht
  have hu := hz ht
  simp only [J,hb,neg_lt_neg_iff] at hu
  refine ⟨?_,?_,hu⟩
  · simp [Fix.path,travel,bias,rad,shear]
  simp [Fix.path,travel,bias,rad,shear,ht]

end Chambers.Ascend
