import DivisorStar261

/-! Weighted radial flux for a nonlinear Dulac divisor. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Beam
open Chambers.Affine
variable {f : Coeff} {V : Plane → ℝ} {β : ℝ} {x : Plane}

def phi (f : Coeff) (V : Plane → ℝ) (β : ℝ) (x : Plane) :=
  V x * tr f x + β * fderiv ℝ V x (vel f x)

structure Test (f : Coeff) (V : Plane → ℝ) (β : ℝ) : Prop where
  smooth : ContDiff ℝ 1 V
  neg : β < 0
  strict : ∀ x, x ≠ 0 → phi f V β x < 0
  beam : ∃ v : Plane, v ≠ 0 ∧ ∀ t : ℝ, 0 ≤ t → 0 < V (t • v)

def density (V : Plane → ℝ) (β : ℝ) (x : Plane) := -Real.exp (β * Real.log (V x))
def force (f : Coeff) (V : Plane → ℝ) (β : ℝ) (x : Plane) := density V β x • vel f x

namespace Test
variable (h : Test f V β)
include h

theorem initial : 0 < V 0 := by
  obtain ⟨v,_,hv⟩ := h.beam
  simpa using hv 0 le_rfl

theorem cut : crosses f V := by
  intro x hx
  have he := h.strict x (fun e => (e ▸ h.initial).ne' hx)
  rw [phi,hx,zero_mul,zero_add] at he
  exact pos_of_mul_neg_right he h.neg.le

theorem reg (hv : V x ≠ 0) : ContDiffAt ℝ 1 (force f V β) x := by
  have ht : ContDiff ℝ 1 (vel f) := by unfold vel hom; fun_prop
  exact ((contDiffAt_const.mul (h.smooth.contDiffAt.log hv)).exp.neg).smul ht.contDiffAt

theorem diff (hv : V x ≠ 0) (w : Plane) :
    fderiv ℝ (force f V β) x w =
    density V β x • Lyap.homD f (x,1) (w,0) +
    (density V β x * (β * (fderiv ℝ V x w / V x))) • vel f x := by
  let y := Flux.ray x w
  have hy : HasDerivAt y w 0 := Flux.ray_deriv _ _ _
  have he : y 0 = x := by simp [y,Flux.ray]
  have hx := (h.smooth.differentiable one_ne_zero (y 0)).hasFDerivAt.comp_hasDerivAt 0 hy
  have hj := ((hx.log (by simpa [he] using hv)).const_mul β).exp.neg
  have hk := Lyap.hom_rate f (hy.prodMk (hasDerivAt_const 0 (1:ℝ)))
  have hd := ((h.reg (he.symm ▸ hv)).differentiableAt one_ne_zero).hasFDerivAt
  have hg := (hd.comp_hasDerivAt 0 hy).unique (hj.smul hk)
  simpa only [he,comp_apply,Pi.neg_apply,density,vel,neg_mul] using hg

theorem divergence (hv : V x ≠ 0) :
    Flux.div (force f V β) x = density V β x / V x * phi f V β x := by
  let u := vel f x
  have he : u = u.1 • ((1,0):Plane) + u.2 • ((0,1):Plane) := by ext <;> simp
  have he' : fderiv ℝ V x (vel f x) = u.1*fderiv ℝ V x (1,0)+u.2*fderiv ℝ V x (0,1) := by
    conv_lhs => rw [show vel f x = _ from he,map_add,map_smul,map_smul]
    rfl
  rw [Flux.div,Flux.trace,h.diff hv,h.diff hv,phi,he']
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_add,Prod.snd_add,Lyap.homD,tr,u]
  field_simp
  ring

theorem segment (hx : star V x) : Flux.smooth (force f V β) 0 x := by
  intro r hr
  apply h.reg
  simpa [Flux.ray] using (hx _ hr).ne'

theorem positive (hx : star V x) (hn : x ≠ 0) : 0 < Flux.mean (force f V β) 0 x := by
  have hg (r : ℝ) (hr : r ∈ Ioc (0:ℝ) 1) : 0 < r * Flux.div (force f V β) (Flux.ray 0 x r) := by
    rw [Flux.ray,zero_add]
    have hv := hx r ⟨hr.1.le,hr.2⟩
    rw [h.divergence hv.ne']
    exact mul_pos hr.1 (mul_pos_of_neg_of_neg
      (div_neg_of_neg_of_pos (neg_neg_of_pos (Real.exp_pos _)) hv) (h.strict _ (smul_ne_zero hr.1.ne' hn)))
  exact intervalIntegral.integral_pos zero_lt_one (h.segment hx).div (fun r hr => (hg r hr).le)
    ⟨1,⟨zero_le_one,le_rfl⟩,hg 1 ⟨zero_lt_one,le_rfl⟩⟩

end Test
end Chambers.Beam
