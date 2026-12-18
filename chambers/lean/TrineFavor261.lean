import TrineBack261

/-! The same strict comparison in the common variables
controls both affine crossings and the stationary directions
on the horizon. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Trine.Data
open Chambers.Affine Wheel Lift
variable {w r : Data} {K : Set Plane} {q : Plane} {z u t : ℝ}

structure Favors (w r : Data) : Prop where
  early : w.Good
  late : r.Good
  k : r.k=w.k
  C : r.C=w.C
  v : r.v=w.v
  angle : ∀ z u, 0 ≤ z → -(z+r.C) ≤ u → w.J z u < r.J z u

theorem Good.favors (h : w.Good) (ht : t ∈ Ioo 0 1) : Favors w (w.shrink t) :=
  ⟨h,h.shrink ⟨ht.1,ht.2.le⟩,rfl,rfl,rfl,fun _ _ hz hu => h.bounds.dominates ht hz hu⟩

namespace Favors
variable (h : w.Favors r)
include h

theorem cmp : r.U₃ z u-w.U₃ z u=(r.J z u-w.J z u)*u := by rw [U₃,U₃,h.k,h.C,h.v];ring

theorem rotor (hf : Node.Focus (jac r.f r.r)) : Rotor w.center := by
  rw [h.late.focal,h.k,h.v,h.C] at hf
  have hv := h.early.v
  have h₁ := h.angle w.v 0 hv.le (neg_nonpos.mpr (add_pos hv h.late.hC).le)
  have h₂ : 0 < w.J w.v 0 := by
    simp only [J,mul_zero,add_zero]
    exact div_pos h.early.last (h.early.bounds.positive hv.le)
  exact rotor_push ((Chart.Tilt.fixed _ _).symm.subset h.early.one.roots.2.2.1)
    (h.early.focal.mpr ((pow_le_pow_left₀ h₂.le h₁.le 2).trans_lt hf)) w.frame w.base h.early.hand

theorem spin (hz : 0 < z) (ht : 0 < t) (hu : -(z+r.C) ≤ u) :
    0 ≤ wedge (vel r.center (r.place z u)) (w.speed r z u t) := by
  have hh := h.early.bounds.positive hz.le
  have ha := h.late.bounds.positive hz.le
  have hs := sub_pos.mpr (h.angle _ _ hz.le hu)
  have he : wedge (vel r.center (r.place z u)) (w.speed r z u t) =
      t*w.H z*(r.H z)^2*(r.J z u-w.J z u)*u^2/z^4 := by
    unfold speed ideal
    rw [show w.U₃ z u-r.U₃ z u = -((r.J z u-w.J z u)*u) by linarith only [h.cmp (z:=z) (u:=u)],
      h.late.field hz]
    simp [wedge];ring
  rw [he];positivity

theorem side (hk : r.Guard K) (hq : w.transfer r q ∈ K ∪ inner K) (hy : 0 < w.Y q) :
    -(w.pz q+r.C) ≤ w.pu q := by
  have ht := hk.side h.late hq
  have hz : 0 < w.pz q := one_div_pos.mpr hy
  rwa [transfer,r.z_at,h.late.u_at hz] at ht

theorem pole (hk : r.Guard K) {s : Space} (hs : s ∈ w.domain r K) (ht : s.2=0)
    (ha : ang w.center s.1=0) : radial w.center s < 0 := by
  have hd := (w.safe r hk h.late).2.1 hs
  obtain ⟨p,hp,he⟩ := hs
  have hy := (hk.far p hp).1
  have h₁ := congrArg Prod.snd he
  rw [back,h_lift,ht] at h₁
  have hz := (mul_eq_zero.mp h₁).resolve_left (w.factor_pos _ _).ne'
  have hv : p.2=0 := (div_eq_zero_iff.mp (show p.2/r.highY p=0 from hz)).resolve_right hy.ne'
  have hp' : 0 < p.1.2 := by simpa [highY,hv] using hy
  let u := r.highU p
  have hx : p.1.1=p.1.2*(u*r.H 0) := by
    unfold u highU
    rw [hz,div_mul_cancel₀ _ (h.late.bounds.positive (x:=0) le_rfl).ne']
    simp [highY,hv];field_simp
  have hs' : s = w.lift 0 u := by rw [←he,back,hz]
  have hY : 0 < s.1.2 := by simpa [hs',lift_eq,raw] using w.factor_pos 0 u
  have hX : s.1.1=s.1.2*(u*w.H 0) := by simp [hs',lift_eq,raw,highX]
  have hr := (hk.covers _ (show p.1 ≠ 0 from fun he => hp'.ne' (congrArg Prod.snd he))).resolve_left
    (hk.toSweep.uncapped hp hv)
  rw [h.late.azimuth hx] at hr
  have hh := h.early.bounds.positive (x:=0) le_rfl
  have hb := h.late.bounds.positive (x:=0) le_rfl
  have h₂ : r.U₃ 0 u ≤ 0 :=
    nonpos_of_mul_nonneg_right hr (mul_neg_of_neg_of_pos (neg_neg_of_pos (pow_pos hp' 3)) (sq_pos_of_pos hb))
  have h₃ : w.U₃ 0 u=0 := (mul_eq_zero.mp ((h.early.azimuth hX).symm.trans ha)).resolve_left
    (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hY.ne')) (pow_ne_zero _ hh.ne'))
  have hU := h.late.angle_side hy (hk.far p hp).2 (region_disk _ hp).2
  rw [hz] at hU
  have h₄ := h.angle 0 u le_rfl hU
  have hu : u < 0 := by
    have hu' : (r.J 0 u-w.J 0 u)*u ≤ 0 := by rw [←h.cmp,h₃,sub_zero];exact h₂
    have he : u ≤ 0 := nonpos_of_mul_nonpos_right hu' (sub_pos.mpr h₄)
    refine he.lt_of_ne ?_
    intro he
    rw [he,U₃] at h₃
    have hh := mul_pos (mul_pos h.early.posK h.early.v) h.early.hC
    linarith only [h₃,hh]
  exact h.early.negative hd ht hY (hX.trans_lt (mul_neg_of_pos_of_neg hY (mul_neg_of_neg_of_pos hu hh))) ha

end Favors
end Chambers.Trine.Data