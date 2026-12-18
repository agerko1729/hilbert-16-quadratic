import Normalize261

/-! Local continuous choice of a real projective direction. The
projection to a fixed affine line could send this root to infinity.
Use instead the line p+t p^perp transverse to the chosen direction. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Affine

private def eqn (p : Plane) (g : Coeff × ℝ) : ℝ :=
  ang g.1 (p + g.2 • perp p)

private theorem smooth (p : Plane) : ContDiff ℝ 1 (eqn p) := by
  unfold eqn ang hom
  fun_prop

private theorem turn_deriv (f : Coeff) (p : Plane) :
    HasDerivAt (fun t : ℝ => ang f (p + t • perp p)) (turn f p) 0 := by
  have x := ((hasDerivAt_id' (0:ℝ)).mul_const (-p.2)).const_add p.1
  have y := ((hasDerivAt_id' (0:ℝ)).mul_const p.1).const_add p.2
  have h₁ := (x.pow 3).const_mul (f 9)
  have h₂ := ((x.pow 2).const_mul (f 10-f 3)).mul y
  have h₃ := (x.const_mul (f 11-f 4)).mul (y.pow 2)
  have h₄ := (y.pow 3).const_mul (-f 5)
  have h := ((h₁.add h₂).add h₃).add h₄
  have he : (fun t : ℝ => ang f (p + t • perp p)) =
      fun t => Binary.cubic (f 9) (f 10-f 3) (f 11-f 4) (-f 5)
        (p.1+t*(-p.2)) (p.2+t*p.1) := by
    funext t
    exact ang_cubic f _ _
  rw [he]
  convert h using 1 <;> try rfl
  simp [turn]
  ring

private theorem deriv (f : Coeff) (p : Plane) (v : ℝ) :
    fderiv ℝ (eqn p) (f,0) (0,v) = v * turn f p := by
  have hc := (hasDerivAt_const (0:ℝ) f).prodMk (hasDerivAt_id' (0:ℝ))
  have he := ((smooth p).differentiable one_ne_zero (f,0)).hasFDerivAt.comp_hasDerivAt 0 hc
  have h₁ : fderiv ℝ (eqn p) (f,0) (0,1) = turn f p :=
    he.unique (turn_deriv f p)
  rw [show ((0,v) : Coeff × ℝ) = v • ((0,1):Coeff × ℝ) by simp, map_smul,h₁,smul_eq_mul]

private theorem invertible (f : Coeff) (p : Plane) (ht : turn f p ≠ 0) :
    ((fderiv ℝ (eqn p) (f,0)).comp (ContinuousLinearMap.inr ℝ Coeff ℝ)).IsInvertible := by
  let g := (turn f p)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := g)
  · apply ContinuousLinearMap.ext
    intro v
    change fderiv ℝ (eqn p) (f,0) (0, (turn f p)⁻¹ * v) = v
    rw [deriv]
    field_simp
  · apply ContinuousLinearMap.ext
    intro v
    change (turn f p)⁻¹ * fderiv ℝ (eqn p) (f,0) (0,v) = v
    rw [deriv]
    field_simp

theorem root_branch' {f : Coeff} {p : Plane} (ht : turn f p ≠ 0) (hp : p ≠ 0) (ha : ang f p = 0) :
    ∃ r : Coeff → Plane, r f = p ∧ ContinuousAt r f ∧
      ∀ᶠ g in 𝓝 f, r g ≠ 0 ∧ ang g (r g) = 0 := by
  have hm := (smooth p).contDiffAt (x := (f,0))
  have hi := invertible f p ht
  let s := hm.implicitFunction one_ne_zero hi
  let r := fun g => p + s g • perp p
  have h₀ : s f = 0 := hm.implicitFunction_apply_self one_ne_zero hi
  have hr : r f = p := by simp [r,h₀]
  have hs : ContinuousAt s f := (hm.contDiffAt_implicitFunction one_ne_zero hi).continuousAt
  have hc : ContinuousAt r f := by unfold r; fun_prop
  refine ⟨r,hr,hc,?_⟩
  filter_upwards [hc.eventually_ne (hr.trans_ne hp),
    hm.eventually_apply_implicitFunction one_ne_zero hi] with g hn he
  have h₁ : eqn p (f,0) = 0 := by simp [eqn,ha]
  exact ⟨hn, he.trans h₁⟩

theorem root_branch {f : Coeff} {p : Plane} (hf : f ∈ U) (hp : p ≠ 0) (ha : ang f p = 0) :
    ∃ r : Coeff → Plane, r f = p ∧ ContinuousAt r f ∧
      ∀ᶠ g in 𝓝 f, r g ≠ 0 ∧ ang g (r g) = 0 :=
  root_branch' (no_repeated_direction hf hp ha) hp ha

set_option maxHeartbeats 1200000 in
theorem change_contAt {X : Type*} [TopologicalSpace X] {p : X}
    {M : X → Matrix2} {v : X → Plane} {f : X → Coeff}
    (hm : ContinuousAt M p) (hv : ContinuousAt v p) (hf : ContinuousAt f p)
    (hn : determinant (M p) ≠ 0) : ContinuousAt (fun x => change (M x) (v x) (f x)) p := by
  let S := {z : (Matrix2 × Plane) × Coeff | determinant z.1.1 ≠ 0}
  have ho : IsOpen S := by
    have hd : Continuous (fun z : (Matrix2 × Plane) × Coeff => determinant z.1.1) := by
      unfold determinant wedge; fun_prop
    exact isOpen_ne_fun hd continuous_const
  let F := fun z : (Matrix2 × Plane) × Coeff => change z.1.1 z.1.2 z.2
  have hc : ContinuousOn F S := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact change_cont continuous_subtype_val.fst.fst continuous_subtype_val.fst.snd
      continuous_subtype_val.snd (fun z : S => z.2)
  have h₁ : ContinuousAt F ((M p,v p),f p) := hc.continuousAt (ho.mem_nhds hn)
  have h₂ : ContinuousAt (fun x => ((M x, v x),f x)) p := (hm.prodMk hv).prodMk hf
  exact h₁.comp (f := fun x => ((M x,v x),f x)) h₂

theorem normalizer_contAt {f : Coeff} (hf : f ∈ U) (r : Coeff → Plane) (hr : ContinuousAt r f)
    (hp : r f ≠ 0) (ha : ang f (r f) = 0) :
    ContinuousAt (fun g => normalizer g (r g)) f := by
  let M := fun g => rotate (r g)
  have hc : ContinuousAt M f := by unfold M rotate; fun_prop
  let G := fun g => change (M g) 0 g
  have hg : ContinuousAt G f :=
    change_contAt hc continuousAt_const continuousAt_id (rotate_pos hp).ne'
  have hreg : G f ∈ U := (change_U (rotate_pos hp).ne' _).mpr hf
  have hzero : G f 9 = 0 := rotate_spec hp ha
  have hfin : ContinuousAt finish (G f) := by
    have hn := abs_ne_zero.2 (horizontal_bounds hreg hzero).1
    unfold finish stretch disc beta kappa
    unfold kappa at hn
    fun_prop (disch := assumption)
  have he : ContinuousAt (fun g => finish (G g)) f := hfin.comp hg
  change ContinuousAt (fun g => compose (finish (G g)) (M g)) f
  have hprod : Continuous (fun A : Matrix2 × Matrix2 => compose A.1 A.2) := by
    unfold compose act; fun_prop
  exact hprod.continuousAt.comp (he.prodMk hc)

/-- Local normalization, including continuity of the normalizing frame
at the given field. This works independently for every angular root. -/
theorem local_normalizer {f : Coeff} (hf : f ∈ U) :
    ∃ M : Coeff → Matrix2, ContinuousAt M f ∧ ∀ᶠ g in 𝓝 f,
      0 < determinant (M g) ∧ AngularNormal (sigma g) (change (M g) 0 g) := by
  obtain ⟨p,hp,ha⟩ := has_root f
  obtain ⟨r,h₀,hr,he⟩ := root_branch hf hp ha
  refine ⟨fun g => normalizer g (r g),
    normalizer_contAt hf r hr (by rwa [h₀]) (by rwa [h₀]),?_⟩
  filter_upwards [open_U.mem_nhds hf,he] with g hg he'
  exact normalizer_spec hg he'.1 he'.2

end Chambers.Affine


