import BinestRect261

/-! Conjugacy between the perturbed and rectangular fields,
including all four equilibrium indices. -/
noncomputable section
namespace Chambers.Binest
open Chambers.Affine

private theorem interpolation (f : Coeff) (z : Space) :
    pairH f z=((1+z.2)/2) • vel f z.1+((1-z.2)/2) • vel f (-z.1)+(z.2^2-1) • vel f 0 := by
  ext <;> simp [pairH,vel,hom] <;> ring

theorem push_vel {M : Matrix2} {u : Plane} {f g : Coeff} (hd : determinant M ≠ 0)
    (hc : ∀ p, vel g (act M p+u) = act M (vel f p)) : Pushes M u f g := by
  have he := change_spec M u f hd
  have hu : ∀ p, vel (change M u f) p = vel g p := by
    intro p
    obtain ⟨v,rfl⟩ := Wheel.surj_frame he p
    rw [he.forward,hc]
  have hv : change M u f = g := by
    apply pair_inj
    funext z
    simp only [interpolation,hu]
  rwa [hv] at he

namespace Data
variable {w : Data} {c : ℝ}
theorem roll_push (hn : 0 < w.n c) (he : 0 < w.e c) (hv : 0 < w.v c) :
    Pushes (w.mat c) (w.vec c) (w.alt c) (w.roll c).wall := by
  apply push_vel (w.mat_pos c hn he).ne'
  intro p
  change vel (w.roll c).wall (w.loc c p) = act (w.mat c) (vel (w.alt c) p)
  apply Prod.ext
  · rw [split_x,loc_L hn he,loc_H hn he hv,loc_Q hn he,roll_k hn hv]
    simp only [roll,mat,act]
    rw [alt_x]
    field_simp;ring
  rw [wall_y,loc_Q hn he]
  simp [mat,act]

theorem HA (w : Data) (ha : w.A ≠ 0) : w.H w.a = (w.X-w.A)*(1+w.Y/w.A) := by
  unfold H O V a Chart.pt;dsimp only;field_simp;ring
theorem HB (w : Data) (hb : w.B ≠ 0) : w.H w.b = (w.B-w.Y)*(1+w.X/w.B) := by
  unfold H O V b Chart.pt;dsimp only;field_simp;ring

theorem Roots.volume (h : w.Roots) (hq : w.q < 0) : w.Z < w.V :=
  (mul_lt_mul_of_pos_right (h.far hq).1 h.B).trans (mul_lt_mul_of_pos_left (h.far hq).2 h.X)
theorem Roots.vpos (h : w.Roots) (hq : w.q < 0) (hn : 0 < w.n c) (he : 0 < w.e c) : 0 < w.v c := by
  refine mul_pos he (sub_pos.mpr ((div_lt_iff₀ hn).mpr ?_))
  have hh := mul_lt_mul_of_pos_right (h.volume hq) hn
  have ha : 0 < w.Z := mul_pos h.A h.B
  unfold n at hh
  unfold j n
  linarith only [ha,hh]

theorem Roots.rolled (h : w.Roots) (hq : w.q < 0) (hn : 0 < w.n c) (he : 0 < w.e c) : (w.roll c).Roots := by
  let u := w.roll c
  have hv := h.vpos hq hn he
  have hA : 0 < u.A := div_pos h.A hn
  have hB : 0 < u.B := mul_pos h.B he
  have hq' : u.q < 0 := div_neg_of_neg_of_pos hq hn
  obtain ⟨hX,hY⟩ := w.polar c hv
  refine ⟨hA,hB,hX,hY,mul_pos_of_neg_of_neg hq' ?_,mul_pos_of_neg_of_neg hq' ?_⟩
  · have ht := loc_H hn he hv w.a
    rw [loc_a hn he h,HA _ hA.ne',HA _ h.A.ne'] at ht
    have hp := mul_pos hn (mul_pos (sub_pos.mpr (h.far hq).1) (add_pos zero_lt_one (div_pos h.Y h.A)))
    have := pos_of_mul_pos_left (ht.symm ▸ hp) (add_pos zero_lt_one (div_pos hY hA)).le
    exact sub_neg.mpr (sub_pos.mp this)
  have ht := loc_H hn he hv w.b
  rw [loc_b hn he h,HB _ hB.ne',HB _ h.B.ne'] at ht
  have hp := mul_neg_of_pos_of_neg hn (mul_neg_of_neg_of_pos (sub_neg.mpr (h.far hq).2) (add_pos zero_lt_one (div_pos h.X h.B)))
  exact neg_of_mul_neg_left (ht.symm ▸ hp) (add_pos zero_lt_one (div_pos hX hB)).le

end Data
end Chambers.Binest
