import BinestProtect261
import Flux261

/-! The radial flux of a quadratic field is a cubic polynomial,
computed by the endpoint-midpoint rule. Its derivative along
a transverse orbit includes the determinant of both velocities. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Binest
open Chambers.Affine

def mid (p q : Plane) := (1/2:ℝ) • (q+p)
def flux6 (g : Coeff) (a p : Plane) :=
  wedge (p-a) (vel g a + (4:ℝ) • vel g (mid a p) + vel g p)
def rate (g : Coeff) (a p v : Plane) :=
  6*wedge v (vel g p)+(tr g a+2*tr g p)*wedge (p-a) v

theorem vel_rate {z : ℝ → Plane} {u : Plane} {t : ℝ} (g : Coeff) (h : HasDerivAt z u t) :
    HasDerivAt (vel g ∘ z) (act (jac g (z t)) u) t := by
  have he := Lyap.hom_rate g (h.prodMk (hasDerivAt_const t (1:ℝ)))
  change HasDerivAt (vel g ∘ z) (Lyap.homD g (z t,1) (u,0)) t at he
  rw [show Lyap.homD g (z t,1) (u,0)=act (jac g (z t)) u by ext <;> simp [Lyap.homD,act,jac]] at he
  exact he

set_option maxHeartbeats 800000 in
theorem flux_rate {z : ℝ → Plane} {u : Plane} {t : ℝ} (g : Coeff) (a : Plane) (h : HasDerivAt z u t) :
    HasDerivAt (flux6 g a ∘ z) (rate g a (z t) u) t := by
  have hm : HasDerivAt (mid a ∘ z) ((1/2:ℝ) • u) t := (h.add_const a).const_smul (1/2:ℝ)
  have hp := (((vel_rate g hm).const_smul (4:ℝ)).const_add (vel g a)).add (vel_rate g h)
  have he := Flux.wedge_rate (h.sub_const a) hp
  convert! he using 1
  simp [rate,wedge,FourCycles.wedge,mid,tr,act,vel,hom,jac];ring

theorem periodic_flat {F d : ℝ → ℝ} {T : ℝ} (h : Periodic F T) (ht : 0 < T)
    (hd : ∀ t, HasDerivAt F (d t) t) (he : ∀ t, 0 ≤ d t) (t : ℝ) : d t = 0 := by
  have hm := monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv.symm ▸ he t)
  have hp : IsLocalMin F t := by
    filter_upwards [lt_mem_nhds (sub_lt_self t ht)] with x hx
    rw [←sub_add_cancel t T,h]
    exact hm hx.le
  exact hp.hasDerivAt_eq_zero (hd t)

theorem Circle.flat {f g : Coeff} {a : Plane} {K : Set Plane} {s : ℝ} (h : Circle f a K)
    (hp : ∀ p ∈ K, 0 ≤ s*rate g a p (vel f p)) : ∀ p ∈ K, s*rate g a p (vel f p)=0 := by
  obtain ⟨z,hz,_,⟨T,hT,ht⟩,rfl⟩ := h.orbit
  let H := fun t => s*flux6 g a (z t)
  have hh : Periodic H T := by intro t; dsimp only [H];rw [ht]
  have hd (t : ℝ) : HasDerivAt H (s*rate g a (z t) (vel f (z t))) t := by
    have he := hz t
    rw [field_eval] at he
    exact (flux_rate g a he).const_mul s
  rintro _ ⟨t,rfl⟩
  exact periodic_flat hh hT hd (fun u => hp _ (mem_range_self u)) t

end Chambers.Binest
