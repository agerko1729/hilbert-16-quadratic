import Field261

/-! Polynomial positivity near the invariant secant.
    The last term is supplied by a small horizontal shear. -/
open Set
noncomputable section
namespace Chambers.Sct.Inlet
namespace Surf
variable {L m φ P S c h d z b : ℝ}
theorem close_side (hz:0<z) (hp:0<P) (hc:0<c) (hs:0<S) (ha:0<φ)
    (hl:0<L) (hh:h<0) (he:S*φ < m*(-h)):
    0 < z*(m+P*z)*h^2-S*φ*h*(L-z)+c*S*(L-z)^2:=by
  have hg:=mul_pos (sub_pos.mpr he) (mul_pos hz (neg_pos.mpr hh))
  have hj:=mul_pos (mul_pos (mul_pos hs ha) (neg_pos.mpr hh)) hl
  have hk:=mul_nonneg (mul_pos hc hs).le (sq_nonneg (L-z))
  have hv:=mul_nonneg hp.le (sq_nonneg (z*h))
  linarith only [hg,hj,hk,hv]
theorem thin_side (hz:0<z) (hp:0<P) (hc:0<c) (hs:0<S) (hb:0<b) (hm: -b*S≤m)
    (he:b*h^2+φ*h < c*d) (hl:2*d ≤ L) (hu:z<d):
    0<z*(m+P*z)*h^2-S*φ*h*(L-z)+c*S*(L-z)^2:=by
  have hi:d<L-z:=by linarith
  have hg:=mul_pos (sub_pos.mpr (he.trans (mul_lt_mul_of_pos_left hi hc))) (mul_pos hs ((hz.trans hu).trans hi))
  have hh:=mul_nonneg (mul_nonneg (mul_pos hb hs).le (sub_nonneg.mpr (hu.trans hi).le)) (sq_nonneg h)
  have hk:=mul_nonneg (mul_nonneg hz.le (sub_nonneg.mpr hm)) (sq_nonneg h)
  have hv:=mul_nonneg hp.le (sq_nonneg (z*h))
  linarith only [hg,hh,hk,hv]
theorem thick_side (hz:d≤z) (hp:0<P) (hc:0<c) (hs:0<S) (hd:0<d)
    (he:S*φ^2 < 4*c*d*(m+P*d)):
    0≤z*(m+P*z)*h^2-S*φ*h*(L-z)+c*S*(L-z)^2 ∧
    (h≠0 → 0<z*(m+P*z)*h^2-S*φ*h*(L-z)+c*S*(L-z)^2):=by
  have hk:0<m+P*d:=pos_of_mul_pos_right ((mul_nonneg hs.le (sq_nonneg φ)).trans_lt he) (by positivity)
  have hh:S*φ^2 < 4*c*z*(m+P*z):=he.trans_le (by have := hd.trans_le hz;gcongr)
  by_cases hn:h=0
  · subst h;simp;positivity
  have hg:=mul_pos (sub_pos.mpr hh) (sq_pos_of_ne_zero hn)
  have ha:=mul_nonneg hs.le (sq_nonneg (2*c*(L-z)-φ*h))
  have hv:0<4*c*(z*(m+P*z)*h^2-S*φ*h*(L-z)+c*S*(L-z)^2):=by linarith only [hg,ha]
  have hh:=pos_of_mul_pos_right hv (by positivity)
  exact ⟨hh.le,fun _=>hh⟩
end Surf
end Chambers.Sct.Inlet