import WallPair261

/-! If the invariant line in the angular saddle direction
contains the other source, take the secant to an off-line
saddle instead. Both wall roots then have positive ordinate. -/
open Set
noncomputable section
namespace Chambers.Wall
open Chambers.Affine
variable {p : Params} {f : Coeff} {x y z v : Plane}

theorem line_blocked (h₀ : 0 ∈ Zeros.sources (form p)) (h₁ : (1,0) ∈ Zeros.saddles (form p))
    (hx : x ∈ Zeros.sources (form p)) (hy : y ∈ Zeros.saddles (form p))
    (hx' : x ≠ 0) (hy' : y ≠ (1,0)) (ht : 0 < Sector.pole (form p) (0,-1)) : Blocked p := by
  have hd := (at_zero p).1 ▸ h₀.2.1
  have hh := (at_zero p).2 ▸ h₀.2.2
  have hk := sub_neg.mp ((at_one p).1 ▸ h₁.2)
  have ha := (axis hx.1 hx' (neq h₁ hx).symm).1
  have hb := (axis hy.1 (neq hy h₀) hy').1
  have hd' : p.d = p.k*x.1 := sub_eq_zero.mp ha
  have hk' : p.k ≠ 0 := by intro he; rw [he,zero_mul] at hd'; linarith
  obtain ⟨he,hs,hq⟩ := pair hk' ha hb hx.1 hy.1 (neq hy hx).symm
  have hpos : 0 < x.1*(x.1-1) := by
    have h : p.k^2 * (x.1*(x.1-1)) = p.d*(p.d-p.k) := by rw [hd']; ring
    exact pos_of_mul_pos_right (h.symm ▸ mul_pos hd (sub_pos.mpr hk)) (sq_nonneg _)
  have hprod : det (form p) x * det (form p) y =
      -(p.k*p.u*(x.2-y.2))^2 * (x.2*y.2) := by
    rw [(jac_axis ha).1,(jac_axis hb).1,show T p y = T p x by unfold T; rw [he],hs]
    ring
  have hv : 0 < x.2*y.2 := pos_of_mul_neg_right
    (hprod ▸ mul_neg_of_pos_of_neg hx.2.1 hy.2) (neg_nonpos.mpr (sq_nonneg _))
  rw [hq,mul_assoc] at hpos
  have hu := pos_of_mul_pos_left hpos hv.le
  have he' : Sector.pole (form p) (0,-1) = -(p.u+p.k)*p.u := by
    simp [Sector.pole,turn,radial,form,hom]; ring
  rw [he'] at ht
  have hkn : p.k < 0 := by linarith [pos_of_mul_pos_left ht hu.le]
  have hx₁ := neg_of_mul_pos_right (hd' ▸ hd) hkn.le
  have hz : 0 < -p.k*x.2 := by
    have hp := (jac_axis ha).2 ▸ hx.2.2
    rcases mul_pos_iff.mp ((jac_axis ha).1 ▸ hx.2.1) with h|h
    · exact h.1
    exact (hp.not_gt (add_neg h.1 h.2)).elim
  have hx₂ := pos_of_mul_pos_right hz (neg_nonneg.mpr hkn.le)
  have hy₂ := pos_of_mul_pos_right hv hx₂.le
  have hw : p.l*x.1 < 0 := by
    have he := mul_neg_of_neg_of_pos (neg_neg_of_pos hu) (add_pos hx₂ hy₂)
    rw [←hs,T] at he
    linarith
  exact ⟨hd,hk',hh,hu.le,.inl (pos_of_mul_neg_left hw hx₁.le).le⟩

end Chambers.Wall
