import SecTurn261

/-! The inverse angular coordinate is smooth away from the origin,
also in the three coefficients of its positive quadratic. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.SecWeak.Map
open Chambers.Affine
variable {a b h : ℝ} {p q : Plane}

def reverse (p q : Plane) (t : ℝ) : Plane →L[ℝ] Plane where
  toFun v := (dot q v/Affine.sq q) • p+(wedge q v/(t*Affine.sq q)) • perp p
  map_add' u v := by ext <;> simp [dot,wedge] <;> ring
  map_smul' c v := by ext <;> simp [dot,wedge] <;> ring
  cont := by unfold dot wedge;fun_prop

theorem reverse_ray (p : Plane) (hq : q≠0) (t : ℝ) : reverse p q t q=p := by
  have h₁ : dot q q=Affine.sq q := by unfold dot Affine.sq;ring
  have h₂ : wedge q q=0 := by unfold wedge;ring
  simp [reverse,h₁,h₂,(sq_pos hq).ne']

theorem reverse_turn (p : Plane) (hq : q≠0) {t : ℝ} (ht : t≠0) :
    reverse p q t (perp q)=t⁻¹ • perp p := by
  have h₁ : dot q (perp q)=0 := by unfold dot perp;ring
  have h₂ : wedge q (perp q)=Affine.sq q := by unfold wedge perp Affine.sq;ring
  have he : Affine.sq q/(t*Affine.sq q)=t⁻¹ := by field_simp [(sq_pos hq).ne']
  simp [reverse,h₁,h₂,he]

theorem eq_id {g : Plane →L[ℝ] Plane} (hp : p≠0) (h₁ : g p=p) (h₂ : g (perp p)=perp p) :
    g=ContinuousLinearMap.id ℝ Plane := by
  apply ContinuousLinearMap.ext;intro v
  change g v=v
  rw [frame hp v,map_add,map_smul,map_smul,h₁,h₂]

theorem undo (hg : Gap a b h) (hp : p≠0) :
    (reverse p (map a b h p) (factor a b h p)).comp (fderiv ℝ (map a b h) p)=
      ContinuousLinearMap.id ℝ Plane := by
  have ht := (factor_pos hg hp).ne'
  apply eq_id hp
  · rw [ContinuousLinearMap.comp_apply,linear_ray hg hp,reverse_ray p (nonzero hg hp)]
  rw [ContinuousLinearMap.comp_apply,linear_turn hg hp,map_smul,
    reverse_turn p (nonzero hg hp) ht,smul_smul,mul_inv_cancel₀ ht,one_smul]

theorem invertible (hg : Gap a b h) (hp : p≠0) :
    (fderiv ℝ (map a b h) p).IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse (g:= reverse p (map a b h p) (factor a b h p))
  · have ht := (factor_pos hg hp).ne'
    apply eq_id (nonzero hg hp)
    · rw [ContinuousLinearMap.comp_apply,reverse_ray p (nonzero hg hp),linear_ray hg hp]
    rw [ContinuousLinearMap.comp_apply,reverse_turn p (nonzero hg hp) ht,map_smul,
      linear_turn hg hp,smul_smul,inv_mul_cancel₀ ht,one_smul]
  exact undo hg hp

theorem back_ne (hg : Gap a b h) (hq : q≠0) : back a b h q≠0 := by
  intro he
  have hv := map_back hg q
  rw [he,map_zero] at hv
  exact hq hv.symm

theorem near_gap {E : Type*} [TopologicalSpace E] {a b h : E → ℝ} {x : E}
    (ha : ContinuousAt a x) (hb : ContinuousAt b x) (hh : ContinuousAt h x)
    (hg : Gap (a x) (b x) (h x)) : ∀ᶠ y in 𝓝 x, Gap (a y) (b y) (h y) :=
  (ha.eventually_const_lt hg.1).and ((hh.pow 2).eventually_lt ((continuousAt_const.mul ha).mul hb) hg.2)

theorem back_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b h : E → ℝ} {q : E → Plane} {x : E}
    (ha : ContDiffAt ℝ 1 a x) (hb : ContDiffAt ℝ 1 b x) (hh : ContDiffAt ℝ 1 h x)
    (hq : ContDiffAt ℝ 1 q x) (hg : Gap (a x) (b x) (h x)) (hn : q x≠0) :
    ContDiffAt ℝ 1 (fun y => back (a y) (b y) (h y) (q y)) x := by
  let p := back (a x) (b x) (h x) (q x)
  have hp : p≠0 := back_ne hg hn
  let eqn := fun z : E × Plane => map (a z.1) (b z.1) (h z.1) z.2 - q z.1
  have he : eqn (x,p)=0 := sub_eq_zero.mpr (map_back hg _)
  have hd : ContDiffAt ℝ 1 eqn (x,p) := by
    exact (smooth (ha.comp (x,p) contDiffAt_fst) (hb.comp (x,p) contDiffAt_fst)
      (hh.comp (x,p) contDiffAt_fst) contDiffAt_snd hg hp).sub (hq.comp (x,p) contDiffAt_fst)
  have dh : (fderiv ℝ eqn (x,p)).comp (ContinuousLinearMap.inr ℝ E Plane)=
        fderiv ℝ (map (a x) (b x) (h x)) p := by
    apply ContinuousLinearMap.ext;intro v
    have h₁ := ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p
    have h₂ := ((hasDerivAt_const (0:ℝ) x).prodMk h₁)
    have h₃ := (hd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 h₂ (by simp)
    have h₄ := ((diff hg hp).hasFDerivAt.comp_hasDerivAt_of_eq 0 h₁ (by simp)).sub_const (q x)
    simpa using h₃.unique h₄
  have hi : ((fderiv ℝ eqn (x,p)).comp (ContinuousLinearMap.inr ℝ E Plane)).IsInvertible := by
    rw [dh];exact invertible hg hp
  apply (hd.contDiffAt_implicitFunction one_ne_zero hi).congr_of_eventuallyEq
  filter_upwards [hd.eventually_apply_implicitFunction one_ne_zero hi,
    near_gap ha.continuousAt hb.continuousAt hh.continuousAt hg] with y hy hgy
  rw [he] at hy
  exact (bijective hgy).1 ((map_back hgy _).trans (sub_eq_zero.mp hy).symm)

end Chambers.SecWeak.Map
