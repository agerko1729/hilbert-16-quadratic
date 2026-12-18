import DivisorDisk261
import Dulac261

/-! Weighted-divergence obstruction to a compact recurrent
orbit or finite network. The divisor can be nonlinear. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Divisor
open Chambers.Affine
variable {f g : Coeff} {m p : Plane} {K : Set Plane}

def phi (f : Coeff) (V : Plane → ℝ) (b : ℝ) (x : Plane) :=
  V x * tr f x + b*fderiv ℝ V x (vel f x)

structure Test (f : Coeff) (m : Plane) where
  V : Plane → ℝ
  a : ℝ
  b : ℝ
  v : Plane
  nonzero : a*b ≠ 0
  smooth : ContDiff ℝ 1 V
  ne : v ≠ 0
  ray : ∀ t ≥ (0:ℝ), 0 < V (m+t • v)
  nonneg : ∀ x, 0 ≤ a*phi f V b x
  pos : ∀ x, V x=0 ∨ vel f x≠0 → 0 < a*phi f V b x

namespace Test
variable (C : Test f m)

def density (p : Plane) := C.a * Real.exp (C.b * Real.log (C.V p))
def force (p : Plane) := C.density p • vel f p

theorem smooth_force (hp : C.V p ≠ 0) : ContDiffAt ℝ 1 C.force p := by
  have hd : ContDiff ℝ 1 (vel f) := by unfold vel hom; fun_prop
  exact (contDiffAt_const.mul (contDiffAt_const.mul (C.smooth.contDiffAt.log hp)).exp).smul hd.contDiffAt

theorem derivative (hn : C.V p ≠ 0) (u : Plane) :
    fderiv ℝ C.force p u =
      C.density p • Lyap.homD f (p,1) (u,0) +
        (C.density p * (C.b * (fderiv ℝ C.V p u / C.V p))) • vel f p := by
  let z := Flux.ray p u
  have hp : z 0 = p := by simp [z,Flux.ray]
  have hz : HasDerivAt z u 0 := Flux.ray_deriv _ _ _
  have hh := (C.smooth.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt_of_eq 0 hz hp.symm
  have hve : HasDerivAt (vel f ∘ z) (Lyap.homD f (p,1) (u,0)) 0 := by
    have h := Lyap.hom_rate f (hz.prodMk (hasDerivAt_const 0 (1:ℝ)))
    change HasDerivAt (vel f ∘ z) (Lyap.homD f (z 0,1) (u,0)) 0 at h
    rwa [hp] at h
  have hw : HasDerivAt (C.density ∘ z) (C.density p * (C.b * (fderiv ℝ C.V p u / C.V p))) 0 := by
    have hi := (((hh.log (by simpa [hp] using hn)).const_mul C.b).exp).const_mul C.a
    convert! hi using 1
    simp only [comp_apply,hp,density]
    ring
  have hd := ((C.smooth_force (hp.symm ▸ hn)).differentiableAt one_ne_zero).hasFDerivAt
  have he := (hd.comp_hasDerivAt 0 hz).unique (hw.smul hve)
  simpa only [comp_apply,hp] using he

theorem divergence (hn : 0 < C.V p) :
    Flux.div C.force p = (Real.exp (C.b*Real.log (C.V p))/C.V p) * (C.a*phi f C.V C.b p) := by
  have he (x : Plane) : fderiv ℝ C.V p x =
      x.1*fderiv ℝ C.V p (1,0) + x.2*fderiv ℝ C.V p (0,1) := by
    rw [←smul_eq_mul,←smul_eq_mul,←map_smul,←map_smul,←map_add]
    congr 1
    ext <;> simp
  rw [Flux.div,Flux.trace,C.derivative hn.ne',C.derivative hn.ne',phi,he (vel f p)]
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_add,Prod.snd_add,
    Lyap.homD,tr,density]
  field_simp
  ring

theorem no_guard (C : Test f 0) (h : Wheel.Guard f K) (hf : (zeros f).Finite) : False := by
  have hcross (p) (hp : C.V p = 0) : -(C.a*C.b)*fderiv ℝ C.V p (vel f p) < 0 := by
    have ht := C.pos _ (.inl hp)
    rw [phi,hp,zero_mul,zero_add,←mul_assoc] at ht
    rwa [neg_mul,neg_neg_iff_pos]
  have hh := h.divisor C.V (C.smooth.differentiable one_ne_zero) (neg_ne_zero.mpr C.nonzero)
    hcross C.ne (by simpa using C.ray)
  have he (p) (hp : p ∈ Wheel.rim K) (s) (hs : s ∈ Icc (0:ℝ) 1) :
      0 < C.V (Flux.ray 0 (p-0) s) := by
    simp only [Flux.ray,sub_zero,zero_add]
    rcases lt_or_eq_of_le hs.2 with hs'|rfl
    · exact hh _ (subset_closure (Wheel.rim_inner hp ⟨hs.1,hs'⟩))
    rw [one_smul]; exact hh _ (Wheel.Guard.rim_closure hp)
  have hs (p) (hp : p ∈ Wheel.rim K) : Flux.smooth C.force 0 (p-0) := fun t ht =>
    C.smooth_force (he p hp t ht).ne'
  have hm (p) (hp : p ∈ Wheel.rim K) (hmove : vel f p ≠ 0) : 0 < Flux.mean C.force 0 (p-0) := by
    apply intervalIntegral.integral_pos zero_lt_one (hs _ hp).div
    · intro s hh
      have hv := he p hp s ⟨hh.1.le,hh.2⟩
      rw [C.divergence hv]
      exact mul_nonneg hh.1.le (mul_nonneg (div_pos (Real.exp_pos _) hv).le (C.nonneg _))
    refine ⟨1,⟨zero_le_one,le_rfl⟩,?_⟩
    have hv := hh _ (Wheel.Guard.rim_closure hp)
    simp only [Flux.ray,one_smul,sub_zero,zero_add,one_mul,C.divergence hv]
    exact mul_pos (div_pos (Real.exp_pos _) hv) (C.pos _ (.inr hmove))
  apply h.no_rise hf (fun p => Flux.flux C.force 0 (p-0))
  · intro p hp
    exact (hs _ hp).cont.comp (f:=fun p : Plane => p-0) (continuousAt_id.sub continuousAt_const)
  intro z t k hk hp hspin hd
  have ha : FourCycles.wedge (k • vel f (z t)) (C.force (z t)) = 0 := by
    simp [FourCycles.wedge,force]; ring
  have ht := Flux.rate hd (hs _ hp) ha
  change 0 < deriv (fun t => Flux.flux C.force 0 (z t-0)) t
  rw [ht.deriv]
  apply mul_pos _ (hm _ hp (Wheel.spin_move hspin))
  convert mul_pos hk hspin using 1
  simp only [sub_zero,Wheel.spin,wedge,FourCycles.wedge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

end Test
end Chambers.Divisor
