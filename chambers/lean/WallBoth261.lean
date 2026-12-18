import WallPair261

/-! When the Jacobian image of a two-nest secant is angular,
there is an invariant line. Relative divergence on the two
sides has the sign of the same affine function of the normal
coordinate. It cannot vanish on both sides. -/
open Set Function
noncomputable section
namespace Chambers.Wall
open Chambers.Affine
variable {p : Params} {m v : Plane} {z : ℝ → Plane}

theorem half (hd : R p m ≠ 0) (h : ∀ t, HasDerivAt z (vel (form p) (z t)) t)
    (hx : FourCycles.Surrounds (range z) m) : ∀ t, 0 < R p m * R p (z t) := by
  let B : FourCycles.Frame := ⟨(1,0),(0,1),by simp [FourCycles.wedge]⟩
  obtain ⟨_,_,a,ha⟩ := B.surrounds_ray hx 1 (by norm_num)
  have ha' : (z a).1 = m.1 := by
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
  have hi : (R p ∘ z) a = R p m := by simp [R,ha']
  rw [hi] at he
  have he' : Barrier.scale f t * (R p m*R p (z t)) = Barrier.scale f a * (R p m)^2 := by
    simp only [comp_apply] at he
    linear_combination R p m * he
  exact pos_of_mul_pos_right (he'.symm ▸ mul_pos (Barrier.scale_pos f a) (sq_pos_of_ne_zero hd))
    (Barrier.scale_pos f t).le

theorem half_segment (h : 0 < R p m * R p v) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    0 < R p m * R p (Flux.ray m (v-m) r) := by
  have he : R p m * R p (Flux.ray m (v-m) r) =
      (1-r)*(R p m)^2 + r*(R p m*R p v) := by simp [R,Flux.ray]; ring
  rw [he]
  rcases hr.1.eq_or_lt with rfl|hr'
  · simpa using sq_pos_of_ne_zero (left_ne_zero_of_mul h.ne')
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hr.2) (sq_nonneg _)) (mul_pos hr' h)

theorem fixed_sign {s : ℝ} (hk : p.k ≠ 0) (hm : R p m ≠ 0)
    (ht : ∀ v, 0 < R p m * R p v → 0 < s*T p v) : ¬occupied (form p) m := by
  rintro ⟨G,hg,hv,hx⟩
  have hz := hg.1
  have hmark : vel (form p) m = 0 := (field_eval _ _).symm.trans hv
  obtain ⟨z,hz',_,⟨P,hP,hper⟩,rfl⟩ := hg.1
  have hd (t : ℝ) : HasDerivAt z (vel (form p) (z t)) t := by
    rw [←field_eval]; exact hz' t
  have hp := half hm hd hx
  let u := Network.sense (form p) m
  let F := fun t => u*s * Flux.flux (force p 0) m (z t-m)
  have he : StrictMono F := by
    apply strictMono_of_deriv_pos
    intro t
    have hsg (r) (hr : r ∈ Icc (0:ℝ) 1) := half_segment (hp t) hr
    have hs : Flux.smooth (force p 0) m (z t-m) :=
      fun r hr => smooth (right_ne_zero_of_mul (hsg r hr).ne')
    have hdiv (r) (hr : r ∈ Ioc (0:ℝ) 1) :
        0 < s*(r*Flux.div (force p 0) (Flux.ray m (z t-m) r)) := by
      have hh := hsg r ⟨hr.1.le,hr.2⟩
      rw [divergence (right_ne_zero_of_mul hh.ne') hk,zero_mul,add_zero]
      have hv : 0 < density p 0 (Flux.ray m (z t-m) r) := Real.exp_pos _
      convert mul_pos (mul_pos hr.1 hv) (ht _ hh) using 1; ring
    have hmean : 0 < s * Flux.mean (force p 0) m (z t-m) := by
      rw [Flux.mean,←intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_pos zero_lt_one (continuousOn_const.mul hs.div)
        (fun r hr => (hdiv r hr).le) ⟨1,⟨zero_le_one,le_rfl⟩,hdiv 1 ⟨zero_lt_one,le_rfl⟩⟩
    have ha : FourCycles.wedge (vel (form p) (z t)) (force p 0 (z t)) = 0 := by
      simp [FourCycles.wedge,force]; ring
    have hh := (Flux.rate (hd t) hs ha).const_mul (u*s)
    change HasDerivAt F _ t at hh
    rw [hh.deriv,mul_mul_mul_comm]
    exact mul_pos (Wheel.turns_on_orbit hz hmark hx (mem_range_self t)) hmean
  have hr := he hP
  simp [F,show z P = z 0 by simpa using hper 0] at hr

theorem no_both (hd : 0 < p.d) (hk : p.d < p.k) (hh : 0 < p.h) :
    ¬(occupied (form p) 0 ∧ occupied (form p) (1,0)) := by
  rintro ⟨h₁,h₂⟩
  have hk' := hd.trans hk
  have hm₁ : 0 < R p 0 := by simpa [R] using hd
  have hm₂ : R p (1,0) < 0 := by simpa [R] using hk
  by_cases hn : p.l = 0
  · exact fixed_sign (s:=1) hk'.ne' hm₁.ne' (by intros; simpa [T,hn] using hh) h₁
  let A := p.l*(p.k*p.h+p.l*p.d)
  have he (v) : p.k*(p.l*T p v) = A - p.l^2 * R p v := by unfold A T R; ring
  by_cases h : A ≤ 0
  · apply fixed_sign (s:=-p.l) hk'.ne' hm₁.ne' _ h₁
    intro v hv
    have hs := mul_pos (sq_pos_of_ne_zero hn) (pos_of_mul_pos_right hv hm₁.le)
    have ht : p.k*(p.l*T p v) < 0 := by rw [he]; linarith
    rw [neg_mul,neg_pos]
    exact neg_of_mul_neg_right ht hk'.le
  apply fixed_sign (s:=p.l) hk'.ne' hm₂.ne _ h₂
  intro v hv
  have hs := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hn) (neg_of_mul_pos_right hv hm₂.le)
  have ht : 0 < p.k*(p.l*T p v) := by rw [he]; linarith
  exact pos_of_mul_pos_right ht hk'.le

theorem dual_ne {f : Coeff} (hc : CW f 0) (h₀ : occupied f 0)
    (h₁ : occupied f v) (hn : v ≠ 0) (ht : 0 < tr f 0) :
    ang f (act (jac f 0) v) ≠ 0 := by
  intro he
  obtain ⟨M,p,h,hm,_⟩ := secant_form hc hn (occupied_focus h₀).1 (occupied_focus h₁).1 he
  have ha := occupied_push h h₀
  have hb : occupied (form p) (1,0) := by
    have he := h.sizes_eq v
    rw [hm,add_zero] at he
    rw [occupied_iff,←he]
    exact occupied_iff.mp h₁
  have hs := (h.eigenvalues 0).1
  rw [act_zero,add_zero,(at_zero p).2] at hs
  have hd : 0 < p.d := by
    have hc := (occupied_focus ha).2
    rw [(at_zero p).1] at hc
    nlinarith only [hc,sq_nonneg (tr (form p) 0)]
  have hk : p.d < p.k := by
    have hc := (occupied_focus hb).2
    rw [(at_one p).1] at hc
    nlinarith only [hc,sq_nonneg (tr (form p) (1,0))]
  exact no_both hd hk (hs.symm ▸ ht) ⟨ha,hb⟩

end Chambers.Wall
