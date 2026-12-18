import PivotTurn261

/-! Any two focal zeros have opposite rotation. For a radial leading
direction a line parallel to this direction separates the two foci
and has constant normal velocity. -/
open Set Filter
noncomputable section
namespace Chambers.Sense
open Chambers.Affine
variable {f : Coeff} {p q v : Plane}

theorem rotation_sign {f : Coeff} {p v : Plane} (h : tr f p^2 < 4*det f p)
    (hv : v ≠ 0) : 0 < Network.sense f p * K f p v := by
  have hf : Node.Focus (jac f p) := by rw [Node.Focus,trace_jac,determinant_jac]; exact h
  exact hf.sign hv

theorem secant (hp : vel f p = 0) (hq : vel f q = 0) :
    K f p (q-p) + K f q (q-p) = 0 := by
  have hi : L f p (q-p)+L f q (q-p) = (2:ℝ) • (vel f q-vel f p) := by
    ext <;> simp [L,jac,act,vel,hom] <;> ring
  rw [hp,hq,sub_zero,smul_zero] at hi
  unfold K
  rw [eq_neg_of_add_eq_zero_left hi]
  simp [wedge]

theorem opposite (hp : vel f p = 0) (hq : vel f q = 0) (hn : q ≠ p)
    (h₁ : tr f p^2 < 4*det f p) (h₂ : tr f q^2 < 4*det f q) :
    Network.sense f p * Network.sense f q < 0 := by
  have he := eq_neg_of_add_eq_zero_left (secant hp hq)
  have h := mul_pos (rotation_sign h₁ (sub_ne_zero.mpr hn)) (rotation_sign h₂ (sub_ne_zero.mpr hn))
  rw [he] at h
  by_contra! hv
  nlinarith only [h,mul_nonneg hv (sq_nonneg (K f q (q-p)))]

theorem contrast (hp : vel f p = 0) (hq : vel f q = 0) (hn : q ≠ p) (hv : v ≠ 0)
    (h₁ : tr f p^2 < 4*det f p) (h₂ : tr f q^2 < 4*det f q) :
    K f p v * K f q v < 0 := by
  by_contra! hh
  nlinarith only [mul_pos (rotation_sign h₁ hv) (rotation_sign h₂ hv),
    mul_nonpos_of_nonpos_of_nonneg (opposite hp hq hn h₁ h₂).le hh]

theorem parallel (f : Coeff) (p v : Plane) (t : ℝ) :
    K f (p+t • v) v = K f p v + 2*t*ang f v := by
  simp [K,L,wedge,act,jac,ang,hom]; ring

theorem separator (hv : v ≠ 0) (ha : ang f v = 0) (hc : K f p v*K f q v < 0) :
    ∃ a : Plane, K f a v = 0 ∧ wedge v (p-a)*wedge v (q-a) < 0 := by
  have hn : wedge v (q-p) ≠ 0 := by
    intro he
    obtain ⟨t,ht⟩ := Equator.proportional hv he
    have hq : q = p+t • v := by rw [←ht]; abel
    rw [hq,parallel,ha,mul_zero,add_zero] at hc
    exact (mul_self_nonneg _).not_gt hc
  let x := K f p v
  let y := K f q v
  let t := x/(x-y)
  have hxy : x-y ≠ 0 := by
    intro hh
    change x*y < 0 at hc
    rw [sub_eq_zero.mp hh] at hc
    exact (mul_self_nonneg _).not_gt hc
  have ht : 0 < t*(1-t) := by
    have he : t*(1-t) = -(x*y)/(x-y)^2 := by unfold t; field_simp; ring
    rw [he]; exact div_pos (neg_pos.mpr hc) (sq_pos_of_ne_zero hxy)
  let a := p+t • (q-p)
  refine ⟨a,?_,?_⟩
  · have he : K f a v = x+t*(y-x) := by simp [a,x,y,K,L,jac,act,wedge]; ring
    rw [he]
    unfold t
    field_simp
    ring
  have he : wedge v (p-a)*wedge v (q-a) = -(t*(1-t))*(wedge v (q-p))^2 := by
    simp [a,wedge]; ring
  rw [he]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos ht) (sq_pos_of_ne_zero hn)

theorem constant (ha : ang f v = 0) (hh : K f p v = 0) (t : ℝ) :
    wedge v (vel f (p+t • v)) = wedge v (vel f p) := by
  have he : wedge v (vel f (p+t • v)) =
      wedge v (vel f p)+t*K f p v+t^2*ang f v := by
    rw [Collar.expansion,act_scale,Axes.hom_scale,ang_eq]
    simp [wedge,K,Q,L]; ring
  rw [he,ha,hh,mul_zero,mul_zero,add_zero,add_zero]

end Chambers.Sense

namespace Chambers.Network
open Chambers.Affine Chambers.Sense
variable {f : Coeff} {N : Network f} {p q a v : Plane}

theorem Uncut.side (hp : N.Uncut p) (ha : ∀ q ∈ N.support, 0 < line a v q) :
    0 < wedge v (p-a) := by
  obtain ⟨u,hu,he⟩ := (N.uncut_iff p).mp hp v
  have hh := ha _ hu
  have h : line a v u = line p v u + u.2*wedge v (p-a) := by
    simp [line,wedge]; ring
  rw [h,he,zero_add] at hh
  exact pos_of_mul_pos_right hh (disk_mem hu).2

theorem negative_line (p v : Plane) (u : Space) : line p (-v) u = -line p v u := by
  simp [line,wedge]; ring

theorem no_side (hp : N.Uncut p) (hq : N.Uncut q) (ha : wedge v (p-a)*wedge v (q-a) < 0) :
    ¬ N.Sided (line a v) := by
  rintro (h|h)
  · exact ha.not_gt (mul_pos (hp.side h) (hq.side h))
  have hn (u : Space) (hu : u ∈ N.support) : 0 < line a (-v) u := by
    rw [negative_line]; exact neg_pos.mpr (h u hu)
  have hs := mul_pos (hp.side hn) (hq.side hn)
  simp only [wedge,Prod.fst_neg,Prod.snd_neg] at *
  linarith only [ha,hs]

end Chambers.Network