import DivisorForce261

/-! A regularized density is differentiable at the equator.
Its divergence has one explicit error term. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Divisor.Gauge
open Chambers.Divisor.Chart
variable {f : Coeff} (C : Gauge f) {a : Plane} {δ : ℝ}

def ρ (δ : ℝ) (p : Plane) := (W p+δ)^C.exponent * Real.exp (C.b * Real.log (C.U (m p)))
def V (δ : ℝ) (p : Plane) := C.ρ δ p • K f p

theorem smoothρ (hδ : 0 < δ) (hw : 0 ≤ W a) (ha : C.U (m a) ≠ 0) : ContDiffAt ℝ 1 (C.ρ δ) a := by
  have hd : ContDiff ℝ 1 (fun p => W p + δ) := by unfold W Affine.sq; fun_prop
  have hk : 0 < W a+δ := add_pos_of_nonneg_of_pos hw hδ
  exact (hd.contDiffAt.rpow_const_of_ne hk.ne').mul
    (contDiffAt_const.mul ((C.smooth.comp smoothm).contDiffAt.log ha)).exp

theorem smoothV (hδ : 0 < δ) (hw : 0 ≤ W a) (ha : C.U (m a) ≠ 0) :
    ContDiffAt ℝ 1 (C.V δ) a := (C.smoothρ hδ hw ha).smul (smoothK f).contDiffAt

theorem dρ (hδ : 0 < δ) (hw : 0 ≤ W a) (ha : C.U (m a) ≠ 0) :
    fderiv ℝ (C.ρ δ) a (K f a) = (C.ρ δ) a *
      (8*L f a+2*L f a*C.exponent*δ/(W a+δ)+2*R a*C.b*fderiv ℝ C.U (m a) (H f a,0)/C.U (m a)) := by
  let r := Flux.ray a (K f a)
  have hr : r 0 = a := by simp [r,Flux.ray]
  have hd : HasDerivAt r (K f a) 0 := Flux.ray_deriv _ _ _
  have hm : HasDerivAt (m ∘ r) (D a (K f a)) 0 := by simpa only [hr] using mrate hd
  have hu := (C.diff (m a)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hm (by simp [hr])
  have ht := ((hu.log (by simpa [hr] using ha)).const_mul C.b).exp
  have hk : 0 < W a+δ := add_pos_of_nonneg_of_pos hw hδ
  have hpow : HasDerivAt (fun t => (W (r t)+δ)^C.exponent)
      (-2*W a*L f a*C.exponent*(W a+δ)^C.exponent/(W a+δ)) 0 := by
    have h₁ := ((Sense.rrule hd).const_sub 1).add_const δ
    apply (h₁.rpow_const (.inl (by simpa only [hr,W] using hk.ne'))).congr_deriv
    rw [hr,radial_rate]
    change _ * _ * (W a+δ)^(C.exponent-1) = _
    rw [Real.rpow_sub hk,Real.rpow_one]; ring
  have hb := hpow.fun_mul ht
  have he := ((C.smoothρ hδ hw ha).differentiableAt one_ne_zero).hasFDerivAt
  have hv := (he.comp_hasDerivAt_of_eq 0 hd hr.symm).unique hb
  rw [hv]
  simp only [Function.comp_apply,hr,
    project,map_sub,map_smul,smul_eq_mul,C.euler,ρ,exponent]
  field_simp; ring

theorem dV (hδ : 0 < δ) (hw : 0 ≤ W a) (ha : C.U (m a) ≠ 0) (u : Plane) :
    fderiv ℝ (C.V δ) a u = (C.ρ δ) a • DK f a u + fderiv ℝ (C.ρ δ) a u • K f a := by
  let r := Flux.ray a u
  have hr : r 0 = a := by simp [r,Flux.ray]
  have hd : HasDerivAt r u 0 := Flux.ray_deriv _ _ _
  have he := ((C.smoothV hδ hw ha).differentiableAt one_ne_zero).hasFDerivAt
  have hg := ((C.smoothρ hδ hw ha).differentiableAt one_ne_zero).hasFDerivAt
  have hh := (hg.comp_hasDerivAt_of_eq 0 hd hr.symm).smul (Krate (f:=f) hd)
  simpa only [Function.comp_apply,hr] using (he.comp_hasDerivAt_of_eq 0 hd hr.symm).unique hh

theorem divV (hδ : 0 < δ) (hw : 0 ≤ W a) (ha : C.U (m a) ≠ 0) :
    Flux.div (C.V δ) a = C.ρ δ a * (2*R a/C.U (m a)*psi f C.b C.U (m a)+2*L f a*C.exponent*δ/(W a+δ)) := by
  have he (x : Plane) : fderiv ℝ (C.ρ δ) a x =
      x.1*fderiv ℝ (C.ρ δ) a (1,0) + x.2*fderiv ℝ (C.ρ δ) a (0,1) := by
    rw [←smul_eq_mul,←smul_eq_mul,←map_smul,←map_smul,←map_add]
    congr 1
    ext <;> simp
  have ht : Flux.div (C.V δ) a = (C.ρ δ) a*(2*R a*Dulac.tau f (m a)-8*L f a)
      + fderiv ℝ (C.ρ δ) a (K f a) := by
    rw [Flux.div,Flux.trace,C.dV hδ hw ha,C.dV hδ hw ha,he (K f a),←divergence]
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_add,Prod.snd_add]
    ring
  have hn := (add_pos_of_nonneg_of_pos hw hδ).ne'
  rw [ht,C.dρ hδ hw ha,psi,H]
  field_simp; ring

end Chambers.Divisor.Gauge
