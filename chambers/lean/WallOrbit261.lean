import Wall261
import Barriers261

/-! The disk around the first mark stays on R>0. There
the radial flux is strictly monotone on any alleged cycle. -/
open Function Set
noncomputable section
namespace Chambers.Wall
open Chambers.Affine
variable {p : Params} {v : Plane} {z : ℝ → Plane}

theorem Blocked.segment (h : Blocked p) (hv : 0 < R p v) :
    ∀ t ∈ Icc (0:ℝ) 1, 0 < R p (Flux.ray 0 v t) := by
  intro t ht
  have he : R p (Flux.ray 0 v t) = (1-t)*p.d+t*R p v := by simp [R,Flux.ray]; ring
  rw [he]
  rcases ht.1.eq_or_lt with rfl|ht'
  · simpa using h.d
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) h.d.le) (mul_pos ht' hv)

theorem Blocked.positive (h : Blocked p) (hv : 0 < R p v) :
    0 < Flux.mean (force p (max p.l 0)) 0 v := by
  have hp : Flux.smooth (force p (max p.l 0)) 0 v := fun t ht => smooth (h.segment hv t ht).ne'
  apply intervalIntegral.integral_pos zero_lt_one hp.div
  · exact fun t ht => mul_nonneg ht.1.le (h.div_pos (h.segment hv t ⟨ht.1.le,ht.2⟩)).le
  exact ⟨1,⟨zero_le_one,le_rfl⟩,mul_pos zero_lt_one (h.div_pos (h.segment hv 1 ⟨zero_le_one,le_rfl⟩))⟩

theorem orbit_side (hd : 0 < p.d) (h : ∀ t, HasDerivAt z (vel (form p) (z t)) t)
    (hx : FourCycles.Surrounds (range z) 0) : ∀ t, 0 < R p (z t) := by
  let B : FourCycles.Frame := ⟨(1,0),(0,1),by simp [FourCycles.wedge]⟩
  obtain ⟨_,_,a,ha⟩ := B.surrounds_ray hx 1 (by norm_num)
  have ha' : (z a).1 = 0 := by
    have he := congrArg Prod.fst ha
    simpa [FourCycles.Frame.point,FourCycles.Frame.x,FourCycles.wedge,B] using he
  let f := fun t => -p.k * (z t).2
  have hc : Continuous f := continuous_const.mul
    (continuous_iff_continuousAt.mpr (fun t => (h t).continuousAt)).snd
  have hr (t) : HasDerivAt (R p ∘ z) (f t * (R p ∘ z) t) t := by
    have hv := h t
    rw [motion] at hv
    have hi : HasDerivAt (fun u => (z u).1) (R p (z t) * (z t).2) t := hv.fst
    exact ((hi.const_mul p.k).const_sub p.d).congr_deriv (by dsimp [f]; ring)
  intro t
  have he := Barrier.linear_constant hc hr t a
  have hi : (R p ∘ z) a = p.d := by simp [R,ha']
  rw [hi] at he
  exact pos_of_mul_pos_right (he.symm ▸ mul_pos (Barrier.scale_pos f a) hd) (Barrier.scale_pos f t).le

theorem Blocked.vacant (b : Blocked p) : ¬occupied (form p) 0 := by
  rintro ⟨G,hg,hv,hx⟩
  have hz := hg.1
  have hmark : vel (form p) 0 = 0 := (field_eval _ _).symm.trans hv
  obtain ⟨z,hz',_,⟨P,hP,hper⟩,rfl⟩ := hg.1
  have hd (t : ℝ) : HasDerivAt z (vel (form p) (z t)) t := by
    rw [←field_eval]; exact hz' t
  have hp := orbit_side b.d hd hx
  let s := max p.l 0
  let u := Network.sense (form p) 0
  let F := fun t => u * Flux.flux (force p s) 0 (z t - 0)
  have he : StrictMono F := by
    apply strictMono_of_deriv_pos
    intro t
    have hm : Flux.smooth (force p s) 0 (z t - 0) := by
      rw [sub_zero]
      exact fun r hr => smooth (b.segment (hp t) r hr).ne'
    have ha : FourCycles.wedge (vel (form p) (z t)) (force p s (z t)) = 0 := by
      simp [FourCycles.wedge,force]; ring
    have hh := (Flux.rate (hd t) hm ha).const_mul u
    change HasDerivAt F _ t at hh
    rw [hh.deriv,←mul_assoc]
    exact mul_pos (Wheel.turns_on_orbit hz hmark hx (mem_range_self t))
      (by rw [sub_zero]; exact b.positive (hp t))
  have hr := he hP
  simp [F,show z P = z 0 by simpa using hper 0] at hr

end Chambers.Wall
