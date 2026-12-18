import Transport261
import Hyper261
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Module

/-! Radial projection of an invertible affine frame on homogeneous
coordinates. On the sphere the clock speed is the length of the
transformed vector. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Projective

def dotMap (x : Space) : Space →L[ℝ] ℝ where
  toFun := dot x
  map_add' u v := by simp [dot]; ring
  map_smul' r v := by simp [dot]; ring
  cont := by unfold dot; fun_prop

theorem dot_scale (s : ℝ) (x y : Space) : dot x (s • y) = s * dot x y := map_smul (dotMap x) s y
theorem dot_add (x y z : Space) : dot x (y+z) = dot x y + dot x z := map_add (dotMap x) y z
theorem dot_both (s : ℝ) (x : Space) : dot (s • x) (s • x) = s^2 * dot x x := by
  simp [dot]; ring

theorem dot_unit_le (x y : Space) (hx : dot x x = 1) (hy : dot y y = 1) : dot x y ≤ 1 := by
  unfold dot at *
  linarith only [hx,hy,sq_nonneg (x.1.1-y.1.1),sq_nonneg (x.1.2-y.1.2),sq_nonneg (x.2-y.2)]

theorem disk_iff (p : Space) : p ∈ disk ↔ dot p p = 1 ∧ 0 ≤ p.2 := by
  simp [dot,disk,pow_two]

theorem disk_ne {p : Space} (h : p ∈ disk) : p ≠ 0 := by
  rintro rfl
  simp [disk] at h

theorem dot_pos {x : Space} (h : x ≠ 0) : 0 < dot x x := by
  by_contra! hn
  unfold dot at hn
  apply h
  ext <;> simp <;> nlinarith only [hn, sq_nonneg x.1.1,sq_nonneg x.1.2,sq_nonneg x.2]

variable (A : Space →L[ℝ] Space)

def rate (p : Space) : ℝ := Real.sqrt (dot (A p) (A p))
def project (p : Space) : Space := (rate A p)⁻¹ • A p

variable {A} (inj : Injective A) {p : Space}
include inj

theorem rate_pos (hp : p ≠ 0) : 0 < rate A p :=
  Real.sqrt_pos.2 (dot_pos (fun h => hp (inj (h.trans (map_zero A).symm))))

theorem project_unit (hp : p ≠ 0) : dot (project A p) (project A p) = 1 := by
  have hn := (rate_pos inj hp).ne'
  have ht := dot_pos (x := A p) (fun h => hp (inj (h.trans (map_zero A).symm)))
  rw [project,dot_both,inv_pow,show dot (A p) (A p) = (rate A p)^2 from
    (Real.sq_sqrt ht.le).symm]
  exact inv_mul_cancel₀ (pow_ne_zero _ hn)

theorem project_eq (hp : p ≠ 0) : rate A p • project A p = A p := by
  rw [project,smul_smul,mul_inv_cancel₀ (rate_pos inj hp).ne',one_smul]

theorem rate_sm (hp : p ≠ 0) : ContDiffAt ℝ 2 (rate A) p := by
  have h : ContDiffAt ℝ 2 (fun q => dot (A q) (A q)) p := by unfold dot; fun_prop
  exact h.sqrt (dot_pos (fun h => hp (inj (h.trans (map_zero A).symm)))).ne'

theorem project_sm (hp : p ≠ 0) : ContDiffAt ℝ 2 (project A) p :=
  ((rate_sm inj hp).inv (rate_pos inj hp).ne').smul A.contDiff.contDiffAt

theorem rate_bound : ∃ c : ℝ, 0 < c ∧ ∀ p ∈ disk, c ≤ rate A p := by
  have hcont : ContinuousOn (rate A) disk :=
    fun _ hp => (rate_sm inj (disk_ne hp)).continuousAt.continuousWithinAt
  have hne : disk.Nonempty := ⟨((0,0),1),by norm_num [disk]⟩
  obtain ⟨p,hp,hmin⟩ := disk_compact.exists_isMinOn hne hcont
  exact ⟨_,rate_pos inj (disk_ne hp), hmin⟩

theorem project_disk (hw : ∀ p, (A p).2 = p.2) : MapsTo (project A) disk disk := by
  intro p hp
  apply (disk_iff _).2
  refine ⟨project_unit inj (disk_ne hp),?_⟩
  change 0 ≤ (rate A p)⁻¹ * (A p).2
  rw [hw]
  exact mul_nonneg (inv_nonneg.mpr (rate_pos inj (disk_ne hp)).le) hp.2

theorem project_inj : InjOn (project A) disk := by
  intro p hp q hq he
  let r := rate A p / rate A q
  have hr : 0 < r := div_pos (rate_pos inj (disk_ne hp)) (rate_pos inj (disk_ne hq))
  have h : p = r • q := inj (by
    rw [map_smul, ← project_eq inj (disk_ne hp), he, project, smul_smul]
    rfl)
  have hx := ((disk_iff _).1 hp).1
  rw [h, dot_both, ((disk_iff _).1 hq).1, mul_one] at hx
  have ht : r = 1 := by nlinarith only [hr,hx]
  rwa [ht,one_smul] at h

theorem project_tangent (hp : p ≠ 0) (v : Space) :
    dot (project A p) (fderiv ℝ (project A) p v) = 0 := by
  let l := dotMap (project A p)
  have hl : IsLocalMax (l ∘ project A) p := by
    filter_upwards [eventually_ne_nhds hp] with x hx
    change dot (project A p) (project A x) ≤ dot (project A p) (project A p)
    rw [project_unit inj hp]
    exact dot_unit_le _ _ (project_unit inj hp) (project_unit inj hx)
  have hd := ((project_sm inj hp).differentiableAt (by norm_num)).hasFDerivAt
  have he := hl.hasFDerivAt_eq_zero (l.hasFDerivAt.comp p hd)
  exact congrArg (fun L : Space →L[ℝ] ℝ => L v) he

theorem differential (hp : p ≠ 0) (v : Space) :
    A v = rate A p • fderiv ℝ (project A) p v +
      fderiv ℝ (rate A) p v • project A p := by
  have hd := ((project_sm inj hp).differentiableAt (by norm_num)).hasFDerivAt
  have hr := ((rate_sm inj hp).differentiableAt (by norm_num)).hasFDerivAt
  have he : A =ᶠ[𝓝 p] fun x => rate A x • project A x := by
    filter_upwards [eventually_ne_nhds hp] with x hx
    exact (project_eq inj hx).symm
  have ht := A.hasFDerivAt.unique ((hr.smul hd).congr_of_eventuallyEq he)
  exact congrArg (fun L : Space →L[ℝ] Space => L v) ht

theorem differential_rate (hp : p ≠ 0) (v : Space) :
    fderiv ℝ (rate A) p v = dot (project A p) (A v) := by
  rw [differential inj hp v, dot_add,dot_scale,dot_scale,
    project_unit inj hp,project_tangent inj hp,mul_one,mul_zero,zero_add]

theorem project_immersion (hp : p ∈ disk) (v : Space) (hv : dot p v = 0)
    (he : fderiv ℝ (project A) p v = 0) : v = 0 := by
  let c := fderiv ℝ (rate A) p v / rate A p
  have h : v = c • p := by
    apply inj
    rw [differential inj (disk_ne hp) v,he,smul_zero,zero_add,map_smul,project,smul_smul]
    rfl
  rw [h,dot_scale,((disk_iff p).mp hp).1,mul_one] at hv
  rw [h,hv,zero_smul]

omit inj in
def ambient (f : Coeff) (p : Space) : Space := (hom f p.1 p.2,0)

omit inj in
theorem compact_proj (f : Coeff) (p : Space) :
    compact f p = ambient f p - dot p (ambient f p) • p := by
  ext <;> simp [compact,ambient,radial,dot]
  ring

omit inj in
theorem ambient_scale (f : Coeff) (p : Space) (r : ℝ) :
    ambient f (r • p) = r^2 • ambient f p := by
  apply Prod.ext
  · exact hom_scale f p.1 p.2 r
  · simp [ambient]

/-- The factor is the length, not its reciprocal, for *forward*
transport of the compactified velocity. The identity holds off the
sphere as well, which is important for the variational equation. -/
theorem project_velocity {f g : Coeff}
    (hfg : ∀ x, ambient g (A x) = A (ambient f x)) (hp : p ≠ 0) :
    fderiv ℝ (project A) p (compact f p) = rate A p • compact g (project A p) := by
  let q := project A p
  let r := rate A p
  have hq : dot q q = 1 := project_unit inj hp
  have he : A p = r • q := (project_eq inj hp).symm
  have hw : A (compact f p) =
      r^2 • ambient g q - (dot p (ambient f p) * r) • q := by
    rw [compact_proj f p,map_sub,map_smul,←hfg,he,ambient_scale,smul_smul]
  have hd := differential inj hp (compact f p)
  rw [differential_rate inj hp,hw] at hd
  change r^2 • ambient g q - (dot p (ambient f p) * r) • q =
    r • fderiv ℝ (project A) p (compact f p) +
      dot q (r^2 • ambient g q - (dot p (ambient f p) * r) • q) • q at hd
  rw [dot_sub_smul,dot_scale,hq,mul_one] at hd
  have hf' : r • fderiv ℝ (project A) p (compact f p) = r • (r • compact g q) := by
    rw [eq_sub_iff_add_eq.mpr hd.symm,compact_proj g q]
    module
  exact smul_right_injective Space (rate_pos inj hp).ne' hf'

theorem transport {f g : Coeff} (hs : ∀ p, saddle f p → saddle g (project A p))
    (hw : ∀ p, (A p).2 = p.2) (hfg : ∀ p, ambient g (A p) = A (ambient f p)) :
    Transport f g (project A) (rate A) where
  sm _ h := project_sm inj (disk_ne h)
  sm_rate _ h := (rate_sm inj (disk_ne h)).of_le (by norm_num)
  bound := rate_bound inj
  hemis := project_disk inj hw
  inj := project_inj inj
  tang _ h v _ := project_tangent inj (disk_ne h) v
  immersion _ h := project_immersion inj h
  lift p h := by
    filter_upwards [eventually_ne_nhds (disk_ne h)] with x hx
    exact project_velocity inj hfg hx
  saddles := hs

end Chambers.Projective
