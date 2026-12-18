import AscendBasinSigns261

/-! Simultaneous decrease of the tested contact
level and the trace ordinate. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open Motion FourCycles
variable {D H : Point → ℝ} {x v : Point} {p : Params} {m : Plane}

theorem go_down (h : AnalyticAt ℝ D x) (hv : col D v x<0) :
    ∀ᶠ z in 𝓝 (x,(0:ℝ)), 0<z.2 → D (glide v z)<D z.1 := by
  have he : 0<col (-D) v x := by
    unfold col
    rw [h.differentiableAt.hasFDerivAt.neg.fderiv]
    exact neg_pos.mpr hv
  filter_upwards [go_up h.neg he] with z hz ht
  exact neg_lt_neg_iff.mp (hz ht)

theorem below (h : Area p) (s : Stack p m) (ht : p.field.trace m<0) : height p (base p)<0 := by
  rcases Params.sign_of_upper_mark h.range s.low.pos s.occupied with hs|hs|hs
  · have hv := hs.2
    rw [Params.α,height_eq h.range,div_pos_iff_of_pos_right (add_pos zero_lt_one h.pos),neg_pos] at hv
    exact hv
  · exact (ht.ne hs.1).elim
  exact (ht.not_gt hs.1).elim

theorem both_down (y : Point) (hb : col H bias x=1) (hr : col H rad x=0)
    (hg : col D rad x≤0) (hz : col D rad x=0 → 0<col D bias x) :
    ∃ v : Point, v.2.1=y.2.1 ∧ v.2.2.1=y.2.2.1 ∧ col H v x<0 ∧ col D v x<0 := by
  have hs : ∃ b c : ℝ, col H y x+b<0 ∧ col D y x+b*col D bias x+c*col D rad x<0 := by
    rcases hg.eq_or_lt with hh|hh
    · obtain ⟨b,h₁,h₂⟩ := exists_lt (min (-col H y x) (-col D y x / col D bias x)) |>.imp
        (fun _ ht => lt_min_iff.mp ht)
      have hu := (lt_div_iff₀ (hz hh)).mp h₂
      exact ⟨b,0,by linarith,by linarith⟩
    let b := -1-col H y x
    refine ⟨b,(-1-col D y x-b*col D bias x)/col D rad x,by dsimp [b];linarith,?_⟩
    rw [div_mul_cancel₀ _ hh.ne]
    linarith
  obtain ⟨b,c,h₁,h₂⟩ := hs
  refine ⟨y+b • bias+c • rad,by simp [bias,rad],by simp [bias,rad],?_,?_⟩
  · unfold col at *
    simpa only [map_add,map_smul,smul_eq_mul,hb,hr,mul_one,mul_zero,add_zero] using h₁
  simpa only [col,map_add,map_smul,smul_eq_mul] using h₂



end Chambers.Ascend.Basin
