import SecInverse261
import SecMargin261

/-! Comparison in the angular coordinates at two different
points on the moving double-root locus. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.SecWeak.Contact.Motion
open Chambers.Affine
variable (m : Motion) (s t : ℝ)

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

theorem square_bound (he : Affine.sq q=Affine.sq p) : ‖q‖≤2*‖p‖ := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (show |p.1|≤‖p‖ from le_max_left _ _)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (show |p.2|≤‖p‖ from le_max_right _ _)
  unfold Affine.sq at he
  have hx : p.1^2≤‖p‖^2 := by nlinarith only [h₁,h₂]
  have hy : p.2^2≤‖p‖^2 := by nlinarith only [h₃,h₄]
  change max |q.1| |q.2|≤_
  apply max_le <;> rw [abs_le] <;> constructor <;>
    nlinarith only [he,hx,hy,norm_nonneg p,sq_nonneg q.1,sq_nonneg q.2]

theorem swap_cont (hs : m.ok s) (ht : m.ok t) : Continuous (m.swap s t) := by
  apply continuous_iff_continuousAt.mpr;intro p
  by_cases hp : p≠0
  · exact (swap_diff hs ht hp).continuousAt
  rw [not_ne_iff.mp hp,Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε/2,half_pos hε,fun {q} hq => ?_⟩
  rw [dist_zero_right] at hq
  rw [swap_zero hs ht,dist_zero_right]
  linarith only [hq,square_bound (swap_sq hs ht q)]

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

end Chambers.SecWeak.Contact.Motion
