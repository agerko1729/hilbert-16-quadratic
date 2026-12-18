import SecCoast261
import SctThreshold261

/-! Angular coordinates for a smooth family with
    constant total radial density. The useful sign
    test is a quadratic form in the secant coordinates. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.SecWeak.Contact
open Chambers.Affine

structure Variation where
  K : ℝ
  B : ℝ → ℝ
  D : ℝ → ℝ
  H : ℝ → ℝ
  sB : ContDiff ℝ 1 B
  sD : ContDiff ℝ 1 D
  sH : ContDiff ℝ 1 H

namespace Variation
variable (m : Variation) (s t : ℝ)
def A := 1+m.K-2*m.B s
def gain := deriv m.B s
def speed := deriv m.D s
def push := deriv m.H s
theorem sA : ContDiff ℝ 1 m.A := contDiff_const.sub (contDiff_const.mul m.sB)
theorem cA : Continuous m.A := m.sA.continuous
theorem cB : Continuous m.B := m.sB.continuous
theorem cD : Continuous m.D := m.sD.continuous
theorem cH : Continuous m.H := m.sH.continuous
theorem b_diff : HasDerivAt m.B (m.gain s) s := (m.sB.differentiable one_ne_zero s).hasDerivAt
theorem h_diff : HasDerivAt m.H (m.push s) s := (m.sH.differentiable one_ne_zero s).hasDerivAt
theorem d_diff : HasDerivAt m.D (m.speed s) s := (m.sD.differentiable one_ne_zero s).hasDerivAt
theorem a_diff : HasDerivAt m.A (-2*m.gain s) s := by
  apply (((m.b_diff s).const_mul 2).const_sub (1+m.K)).congr_deriv;ring

def ok := Gap (m.A s) (m.B s) (m.H s)
abbrev out := Map.map (m.A s) (m.B s) (m.H s)
abbrev inv := Map.back (m.A s) (m.B s) (m.H s)
abbrev θ := Map.factor (m.A s) (m.B s) (m.H s)
abbrev density := SecWeak.D (m.A s) (m.B s) (m.H s)

def swap (p : Plane) := m.inv t (m.out s p)
def ratio (p : Plane) := m.θ s p/m.θ t (m.swap s t p)

theorem weight : m.A s+2*m.B s=m.K+1 := by unfold A;ring

variable {m s t} {p q : Plane}
theorem swap_out (ht : m.ok t) (p : Plane) : m.out t (m.swap s t p)=m.out s p := Map.map_back ht _

theorem swap_inv (hs : m.ok s) (ht : m.ok t) (p : Plane) : m.swap t s (m.swap s t p)=p := by
  rw [swap,swap_out ht];exact Map.back_map hs p

theorem swap_ne (hs : m.ok s) (ht : m.ok t) (hp : p≠0) : m.swap s t p≠0 :=
  Map.back_ne ht (Map.nonzero hs hp)

theorem swap_sq (hs : m.ok s) (ht : m.ok t) (p : Plane) :
    Affine.sq (m.swap s t p)=Affine.sq p := by
  rw [←Map.square ht]
  change Affine.sq (m.out t (m.swap s t p))=_
  rw [swap_out ht];exact Map.square hs _

theorem swap_scale (hs : m.ok s) (ht : m.ok t) (r : ℝ) (p : Plane) :
    m.swap s t (r • p)=r • m.swap s t p := by
  apply (Map.bijective ht).1
  change m.out t (m.swap s t (r • p))=m.out t (r • m.swap s t p)
  rw [swap_out ht]
  exact (Map.map_scale hs r p).trans ((congrArg (r • ·) (swap_out ht p).symm).trans
    (Map.map_scale ht r _).symm)

theorem swap_zero (hs : m.ok s) (ht : m.ok t) : m.swap s t 0=0 := by
  simpa using swap_scale hs ht 0 0

theorem swap_diff (hs : m.ok s) (ht : m.ok t) (hp : p≠0) : DifferentiableAt ℝ (m.swap s t) p :=
  (Map.back_smooth contDiffAt_const contDiffAt_const contDiffAt_const
    (Map.smooth contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_id hs hp)
    ht (Map.nonzero hs hp)).differentiableAt one_ne_zero

theorem swap_cont (hs : m.ok s) (ht : m.ok t) : Continuous (m.swap s t) := by
  apply continuous_iff_continuousAt.mpr;intro p
  by_cases hp : p≠0
  · exact (swap_diff hs ht hp).continuousAt
  rw [not_ne_iff.mp hp,Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε/2,half_pos hε,fun {q} hq => ?_⟩
  rw [dist_zero_right] at hq
  rw [swap_zero hs ht,dist_zero_right]
  linarith only [hq,Motion.square_bound (swap_sq hs ht q)]

theorem swap_linear (hs : m.ok s) (ht : m.ok t) (hp : p≠0) :
    let q := m.swap s t p
    fderiv ℝ (m.swap s t) p p=q ∧
    fderiv ℝ (m.swap s t) p (perp p)=m.ratio s t p • perp q := by
  let q := m.swap s t p
  let J := fderiv ℝ (m.swap s t) p
  have hq : q≠0 := swap_ne hs ht hp
  have he : m.out t ∘ m.swap s t=m.out s := funext (swap_out ht)
  have hd := ((Map.diff ht hq).hasFDerivAt.comp p (swap_diff hs ht hp).hasFDerivAt)
  change HasFDerivAt (m.out t ∘ m.swap s t) ((fderiv ℝ (m.out t) q).comp J) p at hd
  rw [he] at hd
  have hi (v : Plane) : J v=Map.reverse q (m.out s p) (m.θ t q) (fderiv ℝ (m.out s) p v) := by
    rw [hd.fderiv,←swap_out ht p,ContinuousLinearMap.comp_apply]
    exact (congrArg (fun H : Plane →L[ℝ] Plane => H (J v)) (Map.undo ht hq)).symm
  change J p=q ∧ J (perp p)=_
  have hv : m.out s p≠0 := Map.nonzero hs hp
  have hz : m.θ t q≠0 := (Map.factor_pos ht hq).ne'
  constructor
  · rw [hi,show fderiv ℝ (m.out s) p p=m.out s p from Map.linear_ray hs hp,Map.reverse_ray q hv]
  rw [hi,show fderiv ℝ (m.out s) p (perp p)=m.θ s p • perp (m.out s p) from Map.linear_turn hs hp,
    map_smul,Map.reverse_turn q hv hz,smul_smul,ratio,div_eq_mul_inv]

end Variation
end Chambers.SecWeak.Contact
