import Equilibrium261
import Hyper261
import Rates261

/-!
# Robust strict increase for spherical gradient fields

At a nearby field H, correct the original potential by a linear functional
of H. An adjugate cancels the term linear in H arising from the difference
of the two fields. The residual is quadratic in H with uniformly small
coefficients, even near a moving zero of H.
-/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Lyap

/-- Only tangent derivatives of the potential on the hemisphere matter. -/
def Gradient (f : Coeff) (v : Space → ℝ) : Prop :=
  ∀ (z : ℝ → Space) (u : Space) (t : ℝ), z t ∈ disk → dot (z t) u = 0 →
    HasDerivAt z u t → HasDerivAt (v ∘ z) (dot (compact f (z t)) u) t

/-- Action of the *transpose* adjugate, for a matrix with columns a,b,c. -/
def adj (a b c u : Space) : Space := combine (cross b c) (cross c a) (cross a b) u

theorem adj_combine (a b c u w : Space) :
    dot (adj a b c u) (combine a b c w) = vol a b c * dot u w := by
  simp [adj,combine,cross,dot,vol]
  ring

def den (f : Coeff) (z : Space) : ℝ := (jacDet f z)^2 + dot (compact f z) (compact f z)

theorem den_pos {f : Coeff} {z : Space} (h : compact f z = 0 → jacDet f z ≠ 0) :
    0 < den f z := by
  by_cases hz : compact f z = 0
  · simpa [den,hz,dot] using sq_pos_of_ne_zero (h hz)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (dot_pos hz)

def B (f : Coeff) (x : Coeff × Space) : Space :=
  (jacDet x.1 x.2 / den x.1 x.2) • adj
    (jac x.1 x.2 e₁) (jac x.1 x.2 e₂) (jac x.1 x.2 e₃) (compact x.1 x.2 - compact f x.2)

def adjusted (v : Space → ℝ) (f g : Coeff) (z : Space) : ℝ :=
  v z + dot (B f (g,z)) (compact g z)

def test (f : Coeff) (x : Coeff × Space) (u : Space) : ℝ :=
  dot u u * (1 - dot (compact x.1 x.2 - compact f x.2) (compact x.1 x.2) / den x.1 x.2) +
    dot (fderiv ℝ (B f) x (0,u)) u

private theorem smooth_dot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u w : E → Space} (hu : ContDiff ℝ 1 u) (hw : ContDiff ℝ 1 w) :
    ContDiff ℝ 1 (fun z => dot (u z) (w z)) := by unfold dot; fun_prop

private theorem cont_dot {E : Type*} [TopologicalSpace E] {x : E}
    {u w : E → Space} (hu : ContinuousAt u x) (hw : ContinuousAt w x) :
    ContinuousAt (fun z => dot (u z) (w z)) x := by unfold dot; fun_prop

private theorem smooth_cross {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u w : E → Space} (hu : ContDiff ℝ 1 u) (hw : ContDiff ℝ 1 w) :
    ContDiff ℝ 1 (fun z => cross (u z) (w z)) := by unfold cross; fun_prop

set_option maxHeartbeats 800000 in
theorem smooth_jac (u : Space) : ContDiff ℝ 1 (fun x : Coeff × Space => jac x.1 x.2 u) := by
  unfold jac compactD dot radD homD radial hom
  fun_prop

theorem smooth_jacDet : ContDiff ℝ 1 (fun x : Coeff × Space => jacDet x.1 x.2) :=
  smooth_dot (smooth_jac e₁) (smooth_cross (smooth_jac e₂) (smooth_jac e₃))

theorem smooth_den : ContDiff ℝ 1 (fun x : Coeff × Space => den x.1 x.2) :=
  (smooth_jacDet.pow 2).add (smooth_dot compact_smooth compact_smooth)

theorem smooth_B (f : Coeff) (x : Coeff × Space) (hx : den x.1 x.2 ≠ 0) :
    ContDiffAt ℝ 1 (B f) x := by
  have h₁ := smooth_jac e₁
  have h₂ := smooth_jac e₂
  have h₃ := smooth_jac e₃
  have hu : ContDiff ℝ 1 (fun y : Coeff × Space => compact y.1 y.2 - compact f y.2) :=
    compact_smooth.sub (compact_smooth.comp (contDiff_const.prodMk contDiff_snd))
  have hv := ((hu.fst.fst.smul (smooth_cross h₂ h₃)).add
    (hu.fst.snd.smul (smooth_cross h₃ h₁))).add (hu.snd.smul (smooth_cross h₁ h₂))
  exact (smooth_jacDet.contDiffAt.div smooth_den.contDiffAt hx).smul hv.contDiffAt

theorem B_same (f : Coeff) (z : Space) : B f (f,z) = 0 := by
  simp [B,adj,combine]

theorem test_same (f : Coeff) (z u : Space) (hz : den f z ≠ 0) :
    test f (f,z) u = dot u u := by
  have hr := ((hasDerivAt_id (0:ℝ)).smul_const u).const_add z
  have ha := (hasDerivAt_const (0:ℝ) f).prodMk hr
  have dh := (smooth_B f (f,z) hz).differentiableAt one_ne_zero
  have hd := dh.hasFDerivAt.comp_hasDerivAt_of_eq 0 ha (by simp)
  simp only [Function.comp_def,B_same,one_smul] at hd
  have hh := hd.unique (hasDerivAt_const 0 (0:Space))
  simp [test,dot,hh]

theorem test_scale (f : Coeff) (x : Coeff × Space) (u : Space) (t : ℝ) :
    test f x (t • u) = t^2 * test f x u := by
  have hq : ((0:Coeff),t • u) = t • ((0:Coeff),u) := by simp
  unfold test
  rw [hq,map_smul,dot_scale,dot_scale]
  ring


private theorem continuous_variation (u : Space) {B' : Coeff × Space → Space}
    {x : Coeff × Space} (h : ContDiffAt ℝ 1 B' x) :
    ContinuousAt (fun p : (Coeff × Space) × Space =>
      fderiv ℝ B' p.1 (0,p.2)) (x,u) := by
  have hA : ContinuousAt (fun p : (Coeff × Space) × Space =>
      fderiv ℝ B' p.1) (x,u) :=
    (h.continuousAt_fderiv one_ne_zero).comp continuousAt_fst
  have hB : ContinuousAt (fun p : (Coeff × Space) × Space => ((0:Coeff),p.2)) (x,u) :=
    continuousAt_const.prodMk continuousAt_snd
  exact hA.clm_apply hB

private theorem combine_cont {X : Type*} [TopologicalSpace X] {x : X}
    {a b u j : X → Space} {d : X → ℝ} (ha : ContinuousAt a x) (hb : ContinuousAt b x)
    (hu : ContinuousAt u x) (hj : ContinuousAt j x) (hd : ContinuousAt d x) (he : d x ≠ 0) :
    ContinuousAt (fun y => dot (u y) (u y) *
      (1 - dot (a y - b y) (a y) / d y) + dot (j y) (u y)) x := by
  exact ((cont_dot hu hu).mul
      (continuousAt_const.sub ((cont_dot (ha.sub hb) ha).div hd he))).add
    (cont_dot hj hu)

private theorem test_cont (f : Coeff) (x : Coeff × Space) (u : Space)
    (hd : den x.1 x.2 ≠ 0) :
    ContinuousAt (fun p : (Coeff × Space) × Space => test f p.1 p.2) (x,u) := by
  have h₁ : ContinuousAt (fun p : (Coeff × Space) × Space => p.1) (x,u) := continuousAt_fst
  have h₂ : ContinuousAt (fun p : (Coeff × Space) × Space => p.2) (x,u) := continuousAt_snd
  have h₃ : ContinuousAt (fun p : (Coeff × Space) × Space => (f,p.1.2)) (x,u) := by fun_prop
  have H := compact_smooth.continuous.continuousAt.comp h₁
  have G := compact_smooth.continuous.continuousAt.comp h₃
  have D := smooth_den.continuous.continuousAt.comp h₁
  have J := continuous_variation u (smooth_B f x hd)
  have hc := combine_cont H G h₂ J D hd
  exact hc

/-- Compactness in the point and the test direction gives a single
neighborhood working for every nonzero velocity on the hemisphere. -/
theorem test_pos {f : Coeff} (hd : ∀ z ∈ disk, compact f z = 0 → jacDet f z ≠ 0) :
    ∀ᶠ g in 𝓝 f, ∀ z ∈ disk, den g z ≠ 0 ∧ ∀ u : Space, u ≠ 0 → 0 < test f (g,z) u := by
  apply disk_compact.eventually_forall_of_forall_eventually
  intro z hz
  have hn := (den_pos (hd z hz)).ne'
  have hu : ∀ᶠ x in 𝓝 (f,z), ∀ u ∈ Metric.sphere (0 : Space) 1, 0 < test f x u := by
    apply (isCompact_sphere (0 : Space) 1).eventually_forall_of_forall_eventually
    intro u hu
    have h₀ : 0 < test f (f,z) u := by
      rw [test_same f z u hn]
      exact dot_pos (by rintro rfl; simp at hu)
    exact continuousAt_const.eventually_lt (test_cont f (f,z) u hn) h₀
  filter_upwards [smooth_den.continuous.continuousAt.eventually_ne hn,hu] with x hx hu'
  refine ⟨hx,?_⟩
  intro u h₀
  have hn' := norm_pos_iff.mpr h₀
  let t := ‖u‖⁻¹
  have ht : 0 < t := inv_pos.mpr hn'
  have hs : t • u ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    exact inv_mul_cancel₀ hn'.ne'
  have h := hu' _ hs
  rw [test_scale] at h
  exact (mul_pos_iff_of_pos_left (sq_pos_of_pos ht)).mp h

theorem adjusted_cont {v : Space → ℝ} (hv : ContinuousOn v disk) (f g : Coeff)
    (hd : ∀ z ∈ disk, den g z ≠ 0) : ContinuousOn (adjusted v f g) disk := by
  intro z hz
  have hx : ContinuousAt (fun w : Space => (g,w)) z := continuousAt_const.prodMk continuousAt_id
  have hb := (smooth_B f (g,z) (hd z hz)).continuousAt.comp hx
  have hh := compact_smooth.continuous.continuousAt.comp hx
  exact (hv z hz).add (cont_dot hb hh).continuousWithinAt

private lemma adj_jac (g : Coeff) (z u w : Space) :
    dot (adj (jac g z e₁) (jac g z e₂) (jac g z e₃) u) (jac g z w) =
      jacDet g z * dot u w := by
  rw [jac_columns g z w]
  exact adj_combine _ _ _ _ _

private lemma correction (f g : Coeff) (z : Space) (hz : z ∈ disk) (hd : den g z ≠ 0) :
    dot (compact f z) (compact g z) + dot (B f (g,z)) (compactD g z (compact g z)) =
      dot (compact g z) (compact g z) *
        (1 - dot (compact g z - compact f z) (compact g z) / den g z) := by
  rw [← jac_tangent g z _ (tangent_compact g z hz)]
  unfold B
  rw [dot_smul,adj_jac,dot_sub]
  field_simp
  unfold den
  ring

theorem adjusted_rate {f : Coeff} {v : Space → ℝ} (hv : Gradient f v)
    {g : Coeff} {z : ℝ → Space} {t : ℝ} (hz : z t ∈ disk) (hd : den g (z t) ≠ 0)
    (he : HasDerivAt z (compact g (z t)) t) :
    HasDerivAt (adjusted v f g ∘ z) (test f (g,z t) (compact g (z t))) t := by
  have h₁ := hv z _ t hz (tangent_compact g (z t) hz) he
  have h₂ := (hasDerivAt_const t g).prodMk he
  have h₃ := (smooth_B f (g,z t) hd).differentiableAt one_ne_zero
  have hb := h₃.hasFDerivAt.comp_hasDerivAt t h₂
  have hc := h₁.add (dot_rate hb (compact_rate g he))
  convert! hc using 1
  unfold test
  simp only [Function.comp_apply]
  rw [← correction f g (z t) hz hd]
  ring

theorem gradient_robust {f : Coeff} {v : Space → ℝ}
    (hd : ∀ z ∈ disk, compact f z = 0 → jacDet f z ≠ 0)
    (cv : ContinuousOn v disk) (hv : Gradient f v) :
    ∀ᶠ g in 𝓝 f, ContinuousOn (adjusted v f g) disk ∧
      ∀ z : ℝ → Space, Trajectory g z → StrictMono (adjusted v f g ∘ z) := by
  filter_upwards [test_pos hd] with g hg
  refine ⟨adjusted_cont cv f g (fun z hz => (hg z hz).1),?_⟩
  intro z hz
  apply strictMono_of_deriv_pos
  intro t
  rw [(adjusted_rate hv (hz.mem t) (hg _ (hz.mem t)).1 (hz.ode t)).deriv]
  exact (hg _ (hz.mem t)).2 _ (hz.moving t)

theorem mem_of_gradient {f : Coeff} {v : Space → ℝ} (h₁ : ¬badFinite f) (h₂ : ¬badInfinity f)
    (cv : ContinuousOn v disk) (hv : Gradient f v) : f ∈ U := by
  apply mem_of_eventually
  filter_upwards [equilibrium_hyperbolicity_persists h₁ h₂,
    gradient_robust (jac_ne_zero h₁ h₂) cv hv] with g hg h
  have hn := no_dynamics_on g _ h.1 h.2
  rintro (he | he | he | he)
  · exact hg.1 he
  · exact hg.2 he
  · exact hn.1 he
  · exact hn.2 he

end Chambers.Lyap
