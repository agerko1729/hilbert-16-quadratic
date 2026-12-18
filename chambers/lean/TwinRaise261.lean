import Twin261

/-! Raising both source traces preserves vacancy up to any point
at which the other marks are nonfocal and all circuits are affine. -/
open Set Filter
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine Wheel
variable (a : Pair) {e t i : ℝ} {p : Plane} {K : Set Plane}

theorem excluded (h : a.Good) (hm : a.μ ≠ 0) (he : |a.β| < e)
    (hu : a.form e ∈ U) (ho : NoOrbit (a.form e)) (ht : e < t)
    (hi : ¬badInfinity (a.form t)) (ha : ¬badFinite (a.form t))
    (hr : Round (a.form t) (i,0) K) : False := by
  have hh : i^2 = 1 := a.axis h hr.zero rfl
  let F := a.atMark i e
  let G := a.atMark i t
  have hp : Pushes (reflect i) (-1,0) (a.form e) F := a.frame hh e
  have hq : Pushes (reflect i) (-1,0) (a.form t) G := a.frame hh t
  have hs : 0 < tr (a.form e) (i,0) := a.source he hh
  have hf : Node.Focus (jac (a.form e) (i,0)) := by
    have hk := hr.focus
    rw [Node.Focus,trace_jac,determinant_jac,a.index,a.rate]
    rw [a.rate] at hs
    rw [a.index,a.rate] at hk
    nlinarith only [hs,ht,hk]
  have hF := rotor_push (a.root hh) hf hp (base hh) (a.aligned h hh e)
  obtain ⟨hG,hS⟩ := hr.guard hq (base hh) (a.aligned h hh t)
  have hd : 0 < det F 0 := by rw [←base hh,(hp.eigenvalues _).2]; exact a.regular_axis h hh
  have hb : 0 < tr F 0 := by rw [←base hh,(hp.eigenvalues _).1]; exact hs
  have hfin : (zeros G).Finite := by
    refine Zeros.finite (leading_of_good_infinity (fun he => hi (hq.inverse.infinity he))) ?_
    exact fun p hp hh => ha (hq.inverse.finite ⟨p,hp,.inl hh⟩)
  have hshift : Rail.Shift F G (t-e) := by
    intro p
    unfold F G; rw [a.spec hh,a.spec hh]
    ext <;> simp; ring
  exact (a.rail h hm hh t).excluded hG hS (sub_pos.mpr ht) hshift (a.good_axis h hh t)
    hF hd hb (hp.regular.mpr hu) (ho.push hp) hfin

theorem increase (h : a.Good) (hm : a.μ ≠ 0) (he : |a.β| < e)
    (hu : a.form e ∈ U) (ho : NoOrbit (a.form e)) (ht : e < t)
    (hi : ¬badInfinity (a.form t)) (ha : ¬badFinite (a.form t))
    (hk : ∀ p, vel (a.form t) p = 0 → tr (a.form t) p^2 < 4*det (a.form t) p → p.2 = 0)
    (hn : ∀ N : Network (a.form t), N.Interior) : a.form t ∈ U ∧ NoOrbit (a.form t) := by
  have hb (p : Plane) (K : Set Plane) (hr : Round (a.form t) p K) : False := by
    obtain ⟨x,y⟩ := p
    have hy := hk _ hr.zero hr.focus
    change y = 0 at hy
    subst y
    exact a.excluded h hm he hu ho ht hi ha hr
  have hv : NoOrbit (a.form t) := by
    intro z T hz
    obtain ⟨p,hK⟩ := round_orbit hz
    exact hb _ _ hK
  refine ⟨(regular_iff _).mpr ?_,hv⟩
  rintro (he|he|⟨z,T,hz,_⟩|hc)
  · exact ha he
  · exact hi he
  · exact hv _ _ hz
  obtain ⟨N⟩ := network_of_circuit hc
  obtain ⟨p,hp⟩ := N.pivot_interior hi ha (hn N)
  obtain ⟨K,hK⟩ := round_network (hn N) hp
  exact hb _ _ hK

theorem resultant (e : ℝ) : leadResultant (a.form e) = a.g^2*a.v*a.cross := by
  simp [leadResultant,Binary.resultant,cross,form]; ring

theorem vacant_degree (h : a.Good) (hc : 0 < a.cross) (e : ℝ) :
    leadingTag (a.form e) = 0 ∧ LeadingRegular (a.form e) := by
  have hp : 0 < leadResultant (a.form e) := by
    rw [a.resultant]; exact mul_pos (mul_pos (sq_pos_of_pos h.1) h.2.1) hc
  refine ⟨?_,(leading_polynomial _).2 (.inl hp.ne')⟩
  change (if leadResultant (a.form e) < 0 then _ else _) = _
  rw [ite_eq_right hp.not_gt]

theorem good_degree (h : a.Good) (hi : LeadingRegular (a.form e))
    (hl : leadingTag (a.form e) = 0) : 0 < a.cross := by
  have hx : a.cross ≠ 0 := by
    intro hh; apply hi (a.μ,1) (by simp)
    unfold cross at hh
    ext <;> simp [form,hom]
    linarith only [hh]
  rcases lt_or_gt_of_ne hx with hx|hx
  · have hp : leadResultant (a.form e) < 0 := by
      rw [a.resultant]; exact mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos h.1) h.2.1) hx
    change (if leadResultant (a.form e) < 0 then _ else _) = _ at hl
    rw [ite_eq_left hp] at hl
    split at hl <;> omega
  exact hx

theorem finite (h : a.Good) (he : |a.β| < e) (hc : 0 < a.cross) : ¬badFinite (a.form e) := by
  rintro ⟨⟨x,y⟩,hp,hd⟩
  by_cases hy : y = 0
  · subst y
    have hx := a.axis h hp rfl
    have hd' := a.regular_axis (e:=e) h hx
    have ht := a.source he hx
    rcases hd with hd|hd
    · exact hd'.ne' hd
    exact ht.ne' hd.2
  have hd' := a.saddle h hc hp hy
  rcases hd with hd|hd
  · exact hd'.ne hd
  exact hd'.not_gt hd.1

theorem delta_eq (e t : ℝ) : delta (a.form t) = delta (a.form e) := by simp [delta,form]

theorem raise (h : a.Good) (hm : a.μ ≠ 0) (he : |a.β| < e) (hc : 0 < a.cross)
    (hu : a.form e ∈ U) (ho : NoOrbit (a.form e)) (ht : e ≤ t) : a.form t ∈ U := by
  rcases ht.eq_or_lt with rfl|ht
  · exact hu
  obtain ⟨hl,hr⟩ := a.vacant_degree h hc t
  have hi : ¬badInfinity (a.form t) := infinity_regular hr ((a.delta_eq e t).trans_ne (delta_ne_zero hu))
  refine (a.increase h hm he hu ho ht hi (a.finite h (he.trans ht) hc) ?_
    (fun N => N.interior hi (by omega))).1
  intro p hp hd
  by_contra hn
  linarith only [a.saddle h hc hp hn,hd,sq_nonneg (tr (a.form t) p)]

end Chambers.Twin.Pair
