import DivisorSphere261
import PairsRoots261

/-! Certificates using the flux on the whole compactification. -/
open Set
noncomputable section
namespace Chambers.Divisor.Cubic
variable (C : Cubic)

theorem scales (k : ℝ) (hk : 0 < k) (z : Space) : 0 < C.U (k • z) ↔ 0 < C.U z := by
  rw [show C.U (k • z) = k^3*C.U z by simp [U,lin,quad,top]; ring]
  exact mul_pos_iff_of_pos_left (pow_pos hk 3)

theorem meridian {v : Plane} (h₁ : 0 ≤ C.lin v.1 v.2) (h₂ : 0 ≤ C.quad v.1 v.2)
    (h₃ : 0 < C.top v.1 v.2) : ∀ w ≥ (0:ℝ), 0 < C.U (v,w) := by
  intro w hw
  unfold U
  positivity

end Chambers.Divisor.Cubic

namespace Chambers.Pairs
variable {p : Params} {S A B : Set ℝ}

theorem Table.nodal (t : Table p S A B) (hs : ∀ r ∈ A ∪ B, 0 ≤ W p r) :
    ∀ q, vel (F p) q = 0 → tr (F p) q^2 < 4*det (F p) q → q = 0 := by
  intro x hx hf
  rcases solve hx with he | ⟨r,hg,he,rfl⟩
  · exact he
  have hp : r ∈ A ∪ B := by
    rcases t.exhaust r hg with hh | hh
    · have ha := (t.saddle r hh).spec.2.2
      nlinarith only [hf,ha,sq_nonneg (tr (F p) (pt p r))]
    exact hh
  obtain ⟨_,hd,htr⟩ := root hg he
  rw [hd,htr] at hf
  have ha : (Y p r*T p r)^2-4*(Y p r*grad p r) = ((1+r^2)/H p r^2)*W p r := by
    unfold W Y
    field_simp
  exact ((sub_neg.mpr hf).not_ge (ha.symm ▸ mul_nonneg (by positivity) (hs _ hp))).elim

theorem Table.excludes (t : Table p S A B) (hs : ∀ r ∈ A ∪ B, 0 ≤ W p r)
    (hi : ¬badInfinity (F p)) (C : Divisor.Gauge (F p)) (hh : C.Scale)
    (ho : 0 < C.U (0,1)) (hb : C.b < 0) (hd : C.safePower) {v : Plane}
    (hv : v ≠ 0) (hr : ∀ w ≥ (0:ℝ), 0 < C.U (v,w)) : ∀ N : Network (F p), N.Interior := by
  intro N
  have ha : Network.sense (F p) 0 < 0 := by simp [Network.sense,Affine.jac,F]
  exact (C.no_pivot (N.pivot_of_one hi t.simple (t.nodal hs)) ha hh ho hb hd hv hr).elim

end Chambers.Pairs
