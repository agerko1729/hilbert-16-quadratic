import DuetRow261

/-! Admissibility on the second nullcline and the full
invariant-secant locus. -/
open Set
noncomputable section
namespace Chambers.Duet.Row
open Chambers.Affine
variable {w : Row}

structure Good (w : Row) : Prop extends Shape w where
  test : w.C < 0 ∨ w.D < 0

theorem Good.pair (h : Good w) : Pair w.form L R := by
  obtain ⟨hs,ht⟩ := h.toShape.ends
  refine ⟨hs,ht,?_⟩
  intro p hp hn hm
  obtain ⟨y,rfl,hy⟩ := h.toShape.other hp hn hm
  rw [derivative,mul_assoc]
  apply mul_neg_of_pos_of_neg (neg_pos.mpr h.neg)
  unfold poly at hy
  rcases h.test with hc|hc
  · nlinarith only [mul_nonpos_of_nonpos_of_nonneg hc.le (sq_nonneg y),hy,h.toShape.constPos]
  have hh : w.D = (2*w.C*y+w.B)^2 := by unfold D; linear_combination -4*w.C*hy
  exact (hc.not_ge (hh.symm ▸ sq_nonneg _)).elim

theorem Good.nonfocal (h : Good w) : Nonfocal w.form := by
  intro p hp
  rcases lt_or_ge (det w.form p) 0 with hh|hh
  · linarith only [hh,sq_nonneg (tr w.form p)]
  have hd (x : ℝ) : 4*det w.form (x,0) ≤ tr w.form (x,0)^2 := by
    rw [(horizontal _ _).1,(horizontal _ _).2]
    nlinarith only [sq_nonneg (2*w.u*x+w.e*(x+w.m))]
  rcases h.pair.positive hp hh with rfl|rfl
  · exact hd _
  exact hd _

theorem Good.regular (h : Good w) : w.form ∈ U :=
  h.nonfocal.regular h.toShape.infinity.1 (fun p hp he => h.pair.finite ⟨p,hp,.inl he⟩)

theorem Good.vacant (h : Good w) : Wheel.NoOrbit w.form :=
  fun _ _ => (h.nonfocal.clear h.toShape.infinity.1 (simple_of_mem h.regular)).no_orbit

theorem Shape.good (h : Shape w) (hp : Pair w.form L R) : Good w := by
  refine ⟨h,?_⟩
  rcases lt_or_gt_of_ne (right_ne_zero_of_mul h.sign.ne) with hc|hc
  · exact .inl hc
  right
  by_contra! hd
  have hn : ∀ t : ℝ, t^2 = w.D → 0 ≤ t*(-w.B+t) → False := by
    intro t ht hpos
    let y := (-w.B+t)/(2*w.C)
    have he : 2*w.C*y = -w.B+t := mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hc.ne')
    have hpoly : w.poly y = 0 := by
      apply (mul_eq_zero.mp (show (4*w.C)*w.poly y = 0 by
        unfold poly D at *
        linear_combination (2*w.C*y+w.B+t)*he+ht)).resolve_left
      positivity
    have hy : y ≠ 0 := by intro hh; rw [hh] at hpoly; simp [poly,h.constPos.ne'] at hpoly
    have hv : vel w.form (w.whereAt y) = 0 := by rw [nullcline,hpoly]; rfl
    have hh := hp.other _ hv (fun he => hy (congrArg Prod.snd he)) (fun he => hy (congrArg Prod.snd he))
    have hs : 0 ≤ y*t := by
      apply nonneg_of_mul_nonneg_right _ (mul_pos two_pos hc)
      rw [←mul_assoc,he,mul_comm]; exact hpos
    rw [derivative,he,show -w.B+t+w.B = t by ring,mul_assoc] at hh
    exact hh.not_ge (mul_nonneg (neg_pos.mpr h.neg).le hs)
  let t := Real.sqrt w.D
  have ht := Real.sq_sqrt hd
  rcases le_total w.B 0 with hB|hB
  · exact hn t ht (mul_nonneg (Real.sqrt_nonneg _) (by linarith only [Real.sqrt_nonneg w.D,hB]))
  exact hn (-t) (by rw [neg_sq]; exact ht) (mul_nonneg_of_nonpos_of_nonpos
    (neg_nonpos.mpr (Real.sqrt_nonneg _)) (by linarith only [Real.sqrt_nonneg w.D,hB]))

theorem Shape.balanced (h : Shape w) (he : w.B = 0) : Good w := by
  rcases lt_or_gt_of_ne (right_ne_zero_of_mul h.sign.ne) with hc|hc
  · exact ⟨h,.inl hc⟩
  exact ⟨h,.inr (by unfold D; rw [he]; nlinarith only [mul_pos h.constPos hc])⟩

end Chambers.Duet.Row
