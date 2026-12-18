import AscendTerraceMove261

/-! Lowering the linear forcing coefficient strictly
decreases the normalized displacement at any nearby
small root, independently of its radius. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.FlatSheet.Mark
open FourCycles (Params)
open FourCycles.Confinement (Signed)
open Bautin (model)
open Motion
variable {p : Params} (a : Mark p) (H : Signed (field (model p)) (vertex p))

def args' (p : Params) (z : Point) := signs p z.2 z.1
def scaled := a.gap H ∘ args' p
def fall : Point := -Ascend.shear
def pivot (p : Params) : Point := (0,Ascend.base p)

theorem fall_glide (z : Point × ℝ) : glide fall z=(z.1.1,lowerE z.1.2 z.2) := by
  ext <;> simp [fall,glide,Ascend.shear,lowerE,sub_eq_add_neg]

include a in
theorem args_zero : args' p (pivot p)=origin (axis p) := signs_eq a.focus

theorem args_good : AnalyticAt ℝ (args' p) (pivot p) := by
  apply ContDiffAt.analyticAt
  unfold args' signs height ceiling
  fun_prop

theorem scaled_smooth : AnalyticAt ℝ (a.scaled H) (pivot p) := by
  have hv := Signed.gap_analytic H
  rw [←a.args_base] at hv
  have hg := hv.comp a.args_reg
  rw [←a.args_zero] at hg
  exact hg.comp args_good

theorem fall_down (h₅ : Focused.strength p<5) :
    0<col (fun z => -a.scaled H z) fall (pivot p) := by
  let F := a.gap H
  let f := fun t => args' p (glide fall (pivot p,t))
  have hf : f 0=origin (axis p) := by rw [show f 0= args' p (pivot p) by simp [f],a.args_zero]
  have hr : AnalyticAt ℝ f 0 := by
    unfold f
    apply ContDiffAt.analyticAt
    unfold args' signs height ceiling glide
    fun_prop
  have hm : DifferentiableAt ℝ (M F) (f 0) := by rw [hf];exact (M_smooth (a.smooth H) 1).differentiableAt (by norm_num)
  have hd := ((hasDerivAt_id' (0:ℝ)).const_mul p.A).fun_mul ((hm.comp 0 hr.differentiableAt).hasDerivAt)
  have he : (fun t => -a.scaled H (glide fall (pivot p,t))) =ᶠ[𝓝 (0:ℝ)]
      (fun t => p.A*t*(M F ∘ f) t) := by
    have h₀ := factor ((a.jet_weak H h₅).mono fun _ h => h.1)
    rw [←hf] at h₀
    filter_upwards [hr.continuousAt.eventually h₀] with t h
    change -F (f t)=p.A*t*M F (f t)
    have h₁ : (f t).2= -p.A*t := by
      unfold f args' signs
      rw [fall_glide]
      change height p (lowerE (Ascend.base p) t)=_
      rw [lowerE_height]
      unfold height Ascend.base
      rw [a.focus.ceiling_eq];ring
    have h₂ : (f t).1.2=0 := by unfold f args' signs;rw [fall_glide];rfl
    change F (f t)=_ at h
    rw [h,h₁,h₂];ring
  have hn : DifferentiableAt ℝ (fun z => -a.scaled H z) (pivot p) := (a.scaled_smooth H).neg.differentiableAt
  rw [←glide_D fall hn,(hd.congr_of_eventuallyEq he).deriv]
  simpa only [Function.comp_apply,hf,mul_one,mul_zero,zero_mul,add_zero] using
    mul_pos a.range.pos (a.margin_positive H)

theorem small_drop (h₅ : Focused.strength p<5) :
    ∀ᶠ z in 𝓝 (pivot p,(0:ℝ)), 0<z.2 → 0<z.1.1 →
      FourCycles.Confinement.delta (fit p z.1.2).field (a.map z.1.2) z.1.1=0 →
      FourCycles.Confinement.delta (fit p (lowerE z.1.2 z.2)).field (a.map (lowerE z.1.2 z.2)) z.1.1<0 := by
  obtain ⟨H⟩ := (focus_trace a.focus).sectionFlow
  have hg := a.physical H
  rw [←a.args_zero] at hg
  have hv := (args_good (p:=p)).continuousAt.eventually hg
  have ht := (glide_reg fall).continuous.tendsto (pivot p,(0:ℝ))
  rw [stationary] at ht
  filter_upwards [continuousAt_fst.eventually hv,ht.eventually hv,
    go_up (a.scaled_smooth H).neg (a.fall_down H h₅)] with z h₁ h₂ hu ht hr hz
  have hd := hu ht
  rw [fall_glide] at h₂ hd
  have hh := (h₁ hr).2
  have he := (h₂ hr).2
  simp only [args',marks] at hh he
  change _=z.1.1*a.scaled H z.1 at hh
  change _=z.1.1*a.scaled H (z.1.1,lowerE z.1.2 z.2) at he
  have h₀ := (mul_eq_zero.mp (hh.symm.trans hz)).resolve_left hr.ne'
  exact he.trans_lt (mul_neg_of_pos_of_neg hr (by change -_ < -_ at hd;linarith only [hd,h₀]))

end Chambers.Ascend.FlatSheet.Mark