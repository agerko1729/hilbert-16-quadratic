import SkiesMiddleNetFrame261

/-! A multiply occupied mark, or a weak mark with a surrounding
period, forces every saddle network to have the same pivot. In
the presence of a period the two invariant secants cannot
occur simultaneously. -/
open Set Function
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Projective Chart Wheel
variable {f g : Coeff} {p : Plane} {M : Matrix2} {u : Plane} {w : Trine.Data}
def Crowded (f : Coeff) (p : Plane) : Prop :=
  (∃G,Binest.Circle f p G) ∧ ∀s:ℝ,¬Tests.Signed (field f) p s
def Capture (f : Coeff) (p : Plane) : Prop :=
  ∀N : Network f,N.Pivot p ∧ (N.Interior ∨ ∀z∈N.knots,z.2=0)

theorem Capture.pull (hc : Capture g (act M p+u)) (ha : Pushes M u f g)
    (hi : ¬badInfinity f) (hs : SimpleZeros f) (hg : angularTag f=3) : Capture f p := by
  intro N
  obtain ⟨q,hq⟩ := N.pivot_of_three hi hs hg
  obtain ⟨hp,hz⟩ := hc (liftNet ha N)
  have h := congrArg (act (inv M)) (add_right_cancel (lift_match ha hq hp))
  simp only [inv_act _ _ ha.nonsingular] at h
  refine ⟨h ▸ hq,?_⟩
  rcases hz with hz|hz
  · left
    intro z hx
    have he := hz _ (lift_support ha N hx)
    change 0<(rate (extFrame M u) z)⁻¹*z.2 at he
    exact pos_of_mul_pos_right he (inv_nonneg.mpr (Real.sqrt_nonneg _))
  right
  intro z hx
  have he := hz _ ⟨z,hx,rfl⟩
  change (rate (extFrame M u) z)⁻¹*z.2=0 at he
  exact (mul_eq_zero.mp he).resolve_left (inv_ne_zero
    (rate_pos (ext_left M u ha.nonsingular).injective (disk_ne (N.isSaddle hx).1)).ne')

theorem Capture.unrev (hc : Capture (-f) p) : Capture f p := by
  intro N
  obtain ⟨h,hz⟩ := hc (reversed N)
  unfold Network.Interior at hz
  rw [reversed_support] at hz
  refine ⟨⟨by simpa [Node.neg_vel] using h.zero,
     by simpa [Node.neg_tr,Node.neg_det] using h.focus,?_,?_⟩,hz⟩
  · unfold Network.Uncut Network.Sided;rw [←reversed_support N];exact h.uncut
  intro a ha hd hn
  unfold Network.Sided;rw [←reversed_support N]
  exact h.others a (by rw [Node.neg_vel,ha,neg_zero]) (by rw [Node.neg_det];exact hd) hn

namespace Crowded
theorem weak {G : Set Plane} (h : Binest.Circle f p G) (ht : tr f p=0) : Crowded f p := by
  refine ⟨⟨G,h⟩,fun s hs=>?_⟩
  have hh := (hs.2 G h.orbit h.around).1
  rw [field_trace,ht,mul_zero] at hh
  exact hh.false
theorem many {G H : Set Plane} (h : Binest.Circle f p G) (g : Binest.Circle f p H)
    (hn : G≠H) : Crowded f p := by
  refine ⟨⟨G,h⟩,fun s hs=>?_⟩
  have hz := (field_eval f p).trans h.zero
  exact hn (hs.1 (hs.member hz h.orbit h.around).1
    (hs.member hz g.orbit g.around).1)
theorem count (hc : 1<((field f).nest p).encard) : Crowded f p := by
  have hn := Set.encard_pos.mp (lt_trans zero_lt_one hc)
  obtain ⟨G,hG⟩ := hn
  exact ⟨⟨G,hG.1.1,hG.2.2,(field_eval _ _).symm.trans hG.2.1⟩,
    fun _ hs=>hc.not_ge (Set.encard_le_one_iff_subsingleton.mpr hs.1)⟩

variable (hc : Crowded f p)
include hc
theorem push (ha : Pushes M u f g) : Crowded g (act M p+u) := by
  obtain ⟨G,hG⟩ := hc.1
  refine ⟨⟨_,hG.push ha⟩,fun s hs=>hc.2 s ?_⟩
  simpa [act_add,inv_act _ _ ha.nonsingular,add_assoc] using signed_forward ha.inverse hs
theorem rev : Crowded (-f) p := by
  obtain ⟨G,hG⟩ := hc.1
  exact ⟨⟨_,hG.rev⟩,fun s hs=>hc.2 _ (signed_rev hs)⟩
theorem focus : tr f p^2<4*det f p := by
  obtain ⟨G,hG⟩ := hc.1
  simpa only [Node.Focus,trace_jac,determinant_jac] using hG.focus
omit hc in
theorem middle (ha : w.Roots) (hh : Crowded w.f p) : p=w.q := by
  obtain ⟨G,hG⟩ := hh.1
  have hd : 0≤det w.f p := by linarith only [hh.focus,sq_nonneg (tr w.f p)]
  rcases ha.marks hG.zero hd with rfl|he|rfl
  · exact (hh.2 _ ha.signed_west).elim
  · exact he
  exact (hh.2 _ ha.signed_east).elim

theorem capture (hi : ¬badInfinity f) (hs : SimpleZeros f) (hg : angularTag f=3)
    (hh : Ready f) : Capture f p := by
  obtain ⟨w,M,u,ha,hm⟩ := hh
  have hv := hc.push hm.inverse
  apply Capture.pull _ hm.inverse hi hs hg
  have he := middle ha hv
  rw [he] at hv ⊢
  obtain ⟨G,hG⟩ := hv.1
  intro N
  have hn := pivot ha hv.focus N
  refine ⟨hn,?_⟩
  rcases circuit_type ha hn with h|h|h
  · exact .inl h.1
  · exact .inr h.1
  rcases negative_test ha hG with hg|hg
  · exact (hg.ne h.1).elim
  exact (hg.ne h.2).elim

theorem choice (hi : ¬badInfinity f) (hs : SimpleZeros f) (hg : angularTag f=3)
    (hh : Ready f ∨ Ready (-f)) : Capture f p := by
  rcases hh with hh|hh
  · exact hc.capture hi hs hg hh
  exact (hc.rev.capture (Node.neg_infinity hi) (simple_rev hs)
    ((congrArg Prod.fst (Node.neg_profile f)).trans hg) hh).unrev
end Crowded
end Chambers.Skies.Median