import Flux261
import Secant261

/-! A weighted divergence certificate. The multiplier on each
open half-plane is a real power of the absolute value of an
affine linear function. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Dulac
open FourCycles (wedge)
open Angle (along)

def cut (v : Plane) (z : Space) : ℝ := z.2 + along v z.1
def V (v : Plane) (p : Plane) : ℝ := 1 + along v p
def tau (f : Coeff) (z : Space) : ℝ :=
  (f 1+f 8)*z.2 + (2*f 3+f 10)*z.1.1 + (f 4+2*f 11)*z.1.2
def phi (f : Coeff) (β : ℝ) (v : Plane) (z : Space) : ℝ :=
  cut v z * tau f z + β * along v (hom f z.1 z.2)

structure Certificate (f : Coeff) where
  beta : ℝ
  v : Plane
  ne : beta ≠ 0
  origin : vel f 0 = 0
  sign : ∀ z, phi f beta v z ≤ 0
  strict : ∀ z, z.1 ≠ 0 → phi f beta v z < 0

def density (β : ℝ) (v m p : Plane) : ℝ := -V v m * Real.exp (β * Real.log (V v p))
def force (f : Coeff) (β : ℝ) (v m p : Plane) : Plane := density β v m p • vel f p

variable {f : Coeff} {v m p : Plane} {β : ℝ}

theorem affine_cut {z : Space} (hw : z.2 ≠ 0) : cut v z = z.2 * V v (affine z) := by
  unfold cut V along affine
  dsimp only
  field_simp

theorem affine_phi (f : Coeff) (v m : Plane) (β : ℝ) :
    phi f β v (m,1) = V v m * tr f m + β * along v (vel f m) := by
  unfold phi cut V tau tr vel
  dsimp only
  ring

theorem ray_side (hs : 0 < V v m * V v p) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    0 < V v m * V v (Flux.ray m (p-m) t) := by
  have he : V v (Flux.ray m (p-m) t) = (1-t)*V v m + t* V v p := by
    simp [Flux.ray,V,along]; ring
  have hm := mul_self_pos.mpr (left_ne_zero_of_mul hs.ne')
  rw [he]
  rcases ht.1.eq_or_lt with he'|h
  · simpa [← he'] using hm
  linarith [mul_nonneg (sub_nonneg.mpr ht.2) hm.le,mul_pos h hs]

theorem smooth (h : V v p ≠ 0) : ContDiffAt ℝ 1 (force f β v m) p := by
  have hc : ContDiff ℝ 1 (V v) := by unfold V along; fun_prop
  have hd : ContDiff ℝ 1 (vel f) := by unfold vel hom; fun_prop
  exact (contDiffAt_const.mul (contDiffAt_const.mul (hc.contDiffAt.log h)).exp).smul hd.contDiffAt

theorem smooth_segment (h : 0 < V v m * V v p) : Flux.smooth (force f β v m) m (p-m) :=
  fun _ ht => smooth (right_ne_zero_of_mul (ray_side h ht).ne')

theorem derivative (hn : V v p ≠ 0) (u : Plane) :
    fderiv ℝ (force f β v m) p u =
      density β v m p • Lyap.homD f (p,1) (u,0) +
        (density β v m p * (β * (along v u / V v p))) • vel f p := by
  let z := Flux.ray p u
  have hp : z 0 = p := by simp [z,Flux.ray]
  have hz : HasDerivAt z u 0 := Flux.ray_deriv _ _ _
  have hh : HasDerivAt (V v ∘ z) (along v u) 0 := (Angle.d_along v hz).const_add 1
  have hve : HasDerivAt (vel f ∘ z) (Lyap.homD f (p,1) (u,0)) 0 := by
    have h := Lyap.hom_rate f (hz.prodMk (hasDerivAt_const 0 (1:ℝ)))
    change HasDerivAt (vel f ∘ z) (Lyap.homD f (z 0,1) (u,0)) 0 at h
    rwa [hp] at h
  have hw : HasDerivAt (density β v m ∘ z) (density β v m p * (β * (along v u / V v p))) 0 := by
    have hi := (((hh.log (by simpa [hp] using hn)).const_mul β).exp).const_mul (-V v m)
    convert! hi using 1
    simp only [comp_apply,hp,density]
    ring
  have hd := ((smooth (f:=f) (m:=m) (β:=β) (hp.symm ▸ hn)).differentiableAt one_ne_zero).hasFDerivAt
  have he := (hd.comp_hasDerivAt 0 hz).unique (hw.smul hve)
  simpa only [comp_apply,hp] using he

theorem divergence (hn : V v p ≠ 0) :
    Flux.div (force f β v m) p = -(V v m / V v p * Real.exp (β*Real.log (V v p))) *
      phi f β v (p,1) := by
  rw [Flux.div,Flux.trace,derivative hn,derivative hn,affine_phi]
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_add,Prod.snd_add,
    Lyap.homD,along,tr,density]
  field_simp
  ring

namespace Certificate
variable (C : Certificate f)

theorem nonneg (h : 0 < V C.v m * V C.v p) :
    0 ≤ Flux.div (force f C.beta C.v m) p ∧
      (p ≠ 0 → 0 < Flux.div (force f C.beta C.v m) p) := by
  have hv := div_pos_iff.mpr (mul_pos_iff.mp h)
  have hr : -(V C.v m / V C.v p * Real.exp (C.beta*Real.log (V C.v p))) < 0 :=
    neg_neg_of_pos (mul_pos hv (Real.exp_pos _))
  rw [divergence (right_ne_zero_of_mul h.ne')]
  exact ⟨mul_nonneg_of_nonpos_of_nonpos hr.le (C.sign _),
    fun hp => mul_pos_of_neg_of_neg hr (C.strict (p,1) hp)⟩

theorem positive (h : 0 < V C.v m * V C.v p) (hp : p ≠ 0) :
    0 < Flux.mean (force f C.beta C.v m) m (p-m) := by
  apply intervalIntegral.integral_pos zero_lt_one (smooth_segment h).div
  · intro s hs
    exact mul_nonneg hs.1.le (C.nonneg (ray_side h ⟨hs.1.le,hs.2⟩)).1
  · refine ⟨1,⟨zero_le_one,le_rfl⟩,?_⟩
    simpa [Flux.ray] using (C.nonneg h).2 hp

def value (e : ℝ) (m z : Plane) := e * Flux.flux (force f C.beta C.v m) m (z-m)

theorem cont {e : ℝ} (h : 0 < V C.v m * V C.v p) : ContinuousAt (C.value e m) p :=
  continuousAt_const.mul ((smooth_segment h).cont.comp (f:=fun z : Plane => z-m)
    (continuousAt_id.sub continuousAt_const))

theorem rises {z : ℝ → Plane} {e t w : ℝ} (hz : HasDerivAt z (w • vel f (z t)) t)
    (h : 0 < V C.v m * V C.v (z t)) (he : 0 < e * wedge (z t-m) (w • vel f (z t))) :
    0 < deriv (C.value e m ∘ z) t := by
  have hp : z t ≠ 0 := by
    intro hh
    simp [hh,C.origin,wedge] at he
  have hpar : wedge (w • vel f (z t)) (force f C.beta C.v m (z t)) = 0 := by
    simp [force,wedge]; ring
  have hh := (Flux.rate hz (smooth_segment h) hpar).const_mul e
  change HasDerivAt (C.value e m ∘ z) _ t at hh
  rw [hh.deriv,← mul_assoc]
  exact mul_pos he (C.positive h hp)

end Certificate
end Chambers.Dulac
