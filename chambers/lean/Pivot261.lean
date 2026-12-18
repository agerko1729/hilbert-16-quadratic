import AngularRates261

/-! Affine cuts through the other marks exclude all nonsaddles on
every segment from the uncut focus to the recurrent support. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Network
open Chambers.Affine Chambers.Sense
variable {f : Coeff} {N : Network f} {p a v : Plane} {q : Space}

theorem Uncut.segment (h : N.Uncut p) (hs : N.Sided (line a v)) (hq : q ∈ N.support)
    {t : ℝ} (ht : 0 < t) (hu : t*q.2 ≤ 1) : p+t • vector p q ≠ a := by
  intro he
  obtain ⟨k,_,hk⟩ := hs.scale
  obtain ⟨r,hr,h₀⟩ := (N.uncut_iff p).mp h v
  have hi (r : Space) : line a v r = line p v r-r.2*t*line p v q := by
    rw [←he]
    simp [line,vector,wedge]; ring
  have h₁ := hk _ hr
  rw [hi,h₀,zero_sub] at h₁
  have hn : k*line p v q < 0 := by
    by_contra! hn
    nlinarith only [h₁,mul_nonneg (mul_nonneg (disk_mem hr).2 ht.le) hn]
  have h₂ := hk _ hq
  rw [hi] at h₂
  linarith only [h₂,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) hn.le]

structure Pivot (N : Network f) (p : Plane) : Prop where
  zero : vel f p = 0
  focus : tr f p^2 < 4*det f p
  uncut : N.Uncut p
  others : ∀ a, vel f a = 0 → 0 ≤ det f a → a ≠ p → ∃ v, N.Sided (line a v)

def sense (f : Coeff) (p : Plane) := (jac f p).1.2

theorem pivot_of_one {p : Plane} (N : Network f) (hi : ¬badInfinity f) (hs : SimpleZeros f)
    (hu : ∀ q, vel f q = 0 → tr f q ^ 2 < 4*det f q → q = p) : N.Pivot p := by
  obtain ⟨a,ha,hd,he⟩ := N.uncut_mark hi hs
  have hf := N.uncut_focus hi hs ha hd he
  have hh := hu a ha hf
  subst a
  refine ⟨ha,hf,he,?_⟩
  intro b hb hd' hn
  by_contra! hno
  exact hn (hu b hb (N.uncut_focus hi hs hb (lt_of_le_of_ne hd' (hs b hb).symm) hno))

namespace Pivot
variable (h : N.Pivot p)
include h

theorem pos : 0 < det f p := by nlinarith only [h.focus,sq_nonneg (tr f p)]

theorem rotation (hn : v ≠ 0) : 0 < sense f p * K f p v := by
  have hf : Node.Focus (jac f p) := by rw [Node.Focus,trace_jac,determinant_jac]; exact h.focus
  exact hf.sign hn

theorem sense_ne : sense f p ≠ 0 :=
  left_ne_zero_of_mul (h.rotation (v := (1,0)) (by simp)).ne'

theorem vector_ne (hq : q ∈ N.support) : vector p q ≠ 0 := by
  have he : Pushes Id2 0 f f := by
    have ht := change_spec Id2 0 f (show determinant Id2 ≠ 0 by norm_num [determinant,wedge,Id2])
    rwa [change_id] at ht
  apply sub_ne_zero.mpr
  simpa [high,act_id] using (N.sky he).avoids h.zero h.pos hq

theorem knot (hq : q ∈ N.knots) : E f p (vector p q) = 0 ∧ 0 < E' f p (vector p q) := by
  have hn := h.vector_ne (N.knot_mem hq)
  have hk := right_ne_zero_of_mul (h.rotation hn).ne'
  have hs := N.isSaddle hq
  rcases hs.2.2 with ⟨hw,hd⟩|⟨hw,_⟩
  · have ht : p+q.2⁻¹ • vector p q = affine q := by
      ext <;> simp [vector,affine] <;> field_simp <;> ring
    apply finite_index h.zero (inv_pos.mpr hw) _ _ hk hn
    · rw [ht]; exact (finite_zero hw.ne' hs.2.1).2
    rw [ht]; exact hd
  have he : q = (q.1,0) := Prod.ext rfl hw
  have hv : vector p q = q.1 := by simp [vector,hw]
  rw [hv] at hk ⊢
  exact top_index (he ▸ hs) hk

theorem chord (hq : q ∈ N.support) (hs : sense f p*speed f p q < 0)
    (he : E f p (vector p q) = 0) : 0 < E' f p (vector p q) := by
  let v := vector p q
  have hn : v ≠ 0 := h.vector_ne hq
  have hk := h.rotation hn
  have ha : sense f p*ang f v < 0 := by
    change sense f p*(q.2*K f p v + ang f v) < 0 at hs
    nlinarith only [hs,mul_nonneg (disk_mem hq).2 hk.le]
  have hk' := right_ne_zero_of_mul hk.ne'
  have ha' := right_ne_zero_of_mul ha.ne
  have hd := (mul_eq_zero.mp he).resolve_left (mul_ne_zero (neg_ne_zero.mpr hk') ha')
  let t := sense f p*K f p v / (-(sense f p*ang f v))
  have ht : 0 < t := div_pos hk (neg_pos.mpr ha)
  have hu : t*q.2 ≤ 1 := by
    unfold t
    rw [div_mul_eq_mul_div,div_le_iff₀ (neg_pos.mpr ha)]
    change sense f p*(q.2*K f p v + ang f v) < 0 at hs
    linarith only [hs]
  have hh : K f p v + t*ang f v = 0 := by
    unfold t
    field_simp [ha',h.sense_ne]
    ring
  have hx : vel f (p+t • v) = 0 := by
    rw [Axes.quadratic_ray h.zero]
    change t • (L f p v + t • Q f v) = 0
    rw [scaled hd hk' hh,smul_zero]
  have hp : p+t • v ≠ p := by
    intro he
    have hm : t • v = 0 := add_left_cancel (he.trans (add_zero p).symm)
    exact hn ((smul_eq_zero.mp hm).resolve_left ht.ne')
  have hy : det f (p+t • v) < 0 := by
    by_contra! hy
    obtain ⟨w,hw⟩ := h.others _ hx hy hp
    exact h.uncut.segment hw hq ht hu rfl
  exact (finite_index h.zero ht hx hy hk' hn).2

end Pivot
end Chambers.Network