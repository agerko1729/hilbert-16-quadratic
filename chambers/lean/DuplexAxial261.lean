import DualChart261

/-! Away from the weak secant, all other positive-index
equilibria are nodes when the vertical curvature is negative. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Dual
variable {a b c : ℝ} {p : Plane}

theorem focus_secant (ha : 1<a) (hc : c<0) (hp : vel (F a b c) p=0)
    (hf : tr (F a b c) p^2<4*det (F a b c) p) : p.2=0 := by
  obtain ⟨x,y⟩ := p
  change y=0
  by_contra hn
  have h₁ := congrArg Prod.fst hp
  have h₂ := congrArg Prod.snd hp
  simp [F,Double.secant,vel,hom] at h₁ h₂
  have hh : 1-a*x+b*y=0 := (mul_eq_zero.mp
    (show y*(1-a*x+b*y)=0 by linarith only [h₁])).resolve_left hn
  have hj : 0<x*(x-1) := by linarith only [h₂,mul_neg_of_neg_of_pos hc (sq_pos_of_ne_zero hn)]
  have hu : 0<b*y*(2*x-1) := by
    rcases mul_pos_iff.mp hj with h|h
    · exact mul_pos (by linarith only [hh,ha,mul_pos (zero_lt_one.trans ha) h.2])
        (by linarith only [h.2])
    exact mul_pos_of_neg_of_neg (by linarith only [hh,mul_neg_of_pos_of_neg (zero_lt_one.trans ha) h.1])
      (by linarith only [h.1])
  have he : tr (F a b c) (x,y)^2-4*det (F a b c) (x,y)=((a+2*c)*y)^2+4*b*y*(2*x-1) := by
    simp [F,Double.secant,tr,det]
    linear_combination 4*(2*x-1)*hh
  linarith only [hf,he,hu,sq_nonneg ((a+2*c)*y)]

theorem axis_pivot (ha : 1<a) (h : b*(a-2*c)<0) (hc : c<0)
    (hi : ¬badInfinity (F a b c)) (hs : SimpleZeros (F a b c)) (N : Network (F a b c)) :
    ∃ p, N.Pivot p ∧ p.2=0 := by
  have ht (q : Plane) (he : q.2=0) : tr (F a b c) q=0 := by rw [F,Double.trace,he];ring
  let C := cert ha h
  have hu : ∃ p, N.Pivot p := by
    apply N.pivot_of_unique hi hs
    intro p q hp hq hd he hx hy
    obtain ⟨r,hr⟩ := N.inhabit
    have hv := mul_pos (C.uncut_side hx (N.knot_mem hr)) (C.uncut_side hy (N.knot_mem hr))
    rw [mul_mul_mul_comm] at hv
    exact separates ha h _ _ hp hq
      (ht _ (focus_secant ha hc hp (N.uncut_focus hi hs hp hd hx)))
      (ht _ (focus_secant ha hc hq (N.uncut_focus hi hs hq he hy)))
      (pos_of_mul_pos_left hv (mul_self_nonneg _))
  obtain ⟨p,hp⟩ := hu
  exact ⟨p,hp,focus_secant ha hc hp.zero hp.focus⟩
end Chambers.Dual
