import PivotFinite261
import NodeFactor261

/-! An infinite network in a field with just one angular direction
contains both antipodes, so no strict cut through any affine point
is possible. There are exactly two finite zeros, both focal. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Equator
open Chambers.Affine
variable {f : Coeff} {p q : Plane}

theorem radial_unique (hi : ¬badInfinity f) (ht : angularTag f = 1)
    (hp : ang f p = 0) (hq : ang f q = 0) : wedge p q = 0 := by
  by_contra hn
  have hd : delta f < 0 := by
    rcases lt_or_gt_of_ne ((infinity_regular_iff f).mp hi).2 with h|h
    · exact h
    have h' : angularTag f = 3 := ite_eq_left h
    omega
  obtain ⟨a,b,hb,u,v,hh⟩ := Node.has_Q hd
  have h (p : Plane) (hp : p ≠ 0) (ha : ang f p = 0) : u*p.1+v*p.2 = 0 :=
    (mul_eq_zero.mp ((hh p).symm.trans ha)).resolve_left (Node.Q_pos hb hp).ne'
  have h₁ := h p (Axes.wedge_ne_left hn) hp
  have h₂ := h q (Axes.wedge_ne_right hn) hq
  have hu : u = 0 := (mul_eq_zero.mp (show u*wedge p q = 0 by
    unfold wedge; linear_combination q.2*h₁-p.2*h₂)).resolve_right hn
  have hv : v = 0 := (mul_eq_zero.mp (show v*wedge p q = 0 by
    unfold wedge; linear_combination p.1*h₂-q.1*h₁)).resolve_right hn
  simp only [hu,hv,zero_mul,zero_add,mul_zero] at hh
  apply hi
  refine ⟨p,Axes.wedge_ne_left hn,hp,.inr ?_⟩
  rw [←dang_turn]
  simp [dang,hh]

end Chambers.Equator

namespace Chambers.Network
open Chambers.Affine
variable {f : Coeff} {N : Network f} {v p q r : Plane}

theorem boundary_link (h : ¬ N.Interior) : ∃ i j z, N.Track i j z ∧ ∀ t, (z t).2 = 0 := by
  by_contra! hh
  have hp := N.height.sided fun i j z h he => by
    obtain ⟨t,ht⟩ := hh i j z h
    exact ht (he t)
  rcases hp with hp|hp
  · exact h hp
  obtain ⟨a,ha⟩ := N.inhabit
  exact (hp _ (N.knot_mem ha)).not_ge (N.isSaddle ha).1.2

theorem poles (hi : ¬badInfinity f) (ht : angularTag f = 1) (hN : ¬N.Interior) :
    ∃ v : Plane, (v,0) ∈ N.knots ∧ (-v,0) ∈ N.knots := by
  obtain ⟨⟨p,s⟩,⟨q,t⟩,z,e,h⟩ := boundary_link hN
  have hh : (Prod.snd ∘ z) = fun _ => (0:ℝ) := funext h
  have hs : s = 0 := tendsto_nhds_unique
    (continuous_snd.continuousAt.tendsto.comp e.start) (by rw [hh]; exact tendsto_const_nhds)
  have ht' : t = 0 := tendsto_nhds_unique
    (continuous_snd.continuousAt.tendsto.comp e.stop) (by rw [hh]; exact tendsto_const_nhds)
  subst s
  subst t
  obtain ⟨hp,_,ha,_⟩ := Equator.data (N.isSaddle e.left)
  obtain ⟨hq,_,hb,_⟩ := Equator.data (N.isSaddle e.right)
  rcases Equator.antipodal hp hq (Equator.radial_unique hi ht ha hb) with he|he
  · subst q; exact (Equator.cannot_return e.toArc h).elim
  subst q; exact ⟨p,e.left,e.right⟩

theorem poles_uncut (hl : (v,0) ∈ N.knots) (hr : (-v,0) ∈ N.knots) (p : Plane) : N.Uncut p := by
  intro w hw
  obtain ⟨s,_,hs⟩ := hw.scale
  have ha := hs _ (N.knot_mem hl)
  have hb := hs _ (N.knot_mem hr)
  simp only [line,zero_smul,sub_zero,wedge,Prod.fst_neg,Prod.snd_neg] at ha hb
  linarith only [ha,hb]

theorem no_three_focal (hp : vel f p = 0) (hq : vel f q = 0) (hr : vel f r = 0)
    (ha : tr f p^2 < 4*det f p) (hb : tr f q^2 < 4*det f q) (hc : tr f r^2 < 4*det f r)
    (hn : q ≠ p) : r = p ∨ r = q := by
  by_contra! h
  have h₁ := Sense.opposite hp hq hn ha hb
  have h₂ := Sense.opposite hp hr h.1 ha hc
  have h₃ := Sense.opposite hq hr h.2 hb hc
  nlinarith only [mul_pos_of_neg_of_neg h₂ h₃,mul_nonpos_of_nonpos_of_nonneg h₁.le
    (sq_nonneg (sense f r))]

theorem polar_zeros (hi : ¬badInfinity f) (hs : SimpleZeros f) (ht : angularTag f = 1)
    (hN : ¬N.Interior) : ∃ p q, q ≠ p ∧ zeros f = {p,q} ∧
      tr f p^2 < 4*det f p ∧ tr f q^2 < 4*det f q := by
  obtain ⟨v,hv,hv'⟩ := poles hi ht hN
  have hfocus {a : Plane} (ha : a ∈ zeros f) (hd : 0 < det f a) :=
    N.uncut_focus hi hs ha hd (poles_uncut hv hv' a)
  have hlead : leadingTag f = 2 := by by_contra h; exact hN (N.interior hi h)
  have hl := ((infinity_regular_iff f).mp hi).1
  have hcount := (Zeros.index_sum hl hs).2
  have hf := Zeros.finite hl hs
  let S := Zeros.saddles f
  let T := zeros f \ S
  have hS : S ⊆ zeros f := fun _ h => h.1
  have hsum : T.ncard = (zeros f).ncard-S.ncard := ncard_sdiff hS (hf.subset hS)
  change ((zeros f).ncard:ℤ)-2*S.ncard = leadingTag f at hcount
  have hpos : 1 < T.ncard := by omega
  have hT : T.Finite := hf.subset sdiff_subset
  have hp {a : Plane} (ha : a ∈ T) : tr f a^2 < 4*det f a := by
    apply hfocus ha.1
    exact (lt_or_gt_of_ne (hs a ha.1)).resolve_left (fun h => ha.2 ⟨ha.1,h⟩)
  have hnot : ¬ T.Subsingleton := fun h => hpos.not_ge ((ncard_le_one hT).mpr h)
  obtain ⟨q,hq,p,hp',hn⟩ := Set.not_subsingleton_iff.mp hnot
  have hh : T = {p,q} := by
    apply Subset.antisymm _ (insert_subset hp' (singleton_subset_iff.mpr hq))
    intro a ha
    exact no_three_focal hp'.1 hq.1 ha.1 (hp hp') (hp hq) (hp ha) hn
  have ht' : T.ncard = 2 := by rw [hh,ncard_pair hn.symm]
  have he : S = ∅ := (ncard_eq_zero (hf.subset hS)).mp (by omega)
  refine ⟨p,q,hn,?_,hp hp',hp hq⟩
  simpa [T,he] using hh

end Chambers.Network