import Slope261

/-! A slope at a non-increasing zero of the signed radial polynomial
has a common crossing direction on the support of the circuit. Indeed,
the chord between two opposing crossings would contain a nonsaddle zero. -/
open Filter Set
noncomputable section
namespace Chambers.Polar
open Chambers.Affine

private theorem mix {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Icc (0:ℝ) 1) :
    0 < (1-t)*a + t*b := by
  rcases ht.1.eq_or_lt with he|he
  · rw [←he]; simpa
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) ha.le) (mul_pos he hb)

variable {f g : Coeff} {N : Network f} {G : Space → Plane} {s : ℝ}
    (h : Active N g G s)
include h

theorem Active.chord {p q : Space} (hp : p ∈ N.support) (hq : q ∈ N.support)
    {r : ℝ} (hr : D g r = 0) (hd : s*E g r ≤ 0)
    (ha : slope G p = r) (hb : slope G q = r)
    (h₁ : rate g (xval G p) r ≤ 0) (h₂ : 0 ≤ rate g (xval G q) r) : False := by
  let X := fun t : ℝ => (1-t)*xval G p + t*xval G q
  have hc : Continuous (fun t => rate g (X t) r) := by unfold rate X; fun_prop
  have ht : 0 ∈ Icc (rate g (X 0) r) (rate g (X 1) r) := by simp [X,h₁,h₂]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn ht
  have hp' : 0 < s*X t := by
    have hw := mix (h.sign _ hp) (h.sign _ hq) ht
    unfold X
    linarith only [hw]
  have hh : H g r ≠ 0 := by
    intro hc
    have hw : rate g (xval G p) r = 0 := by simpa [rate,hc] using he
    exact h.active hp ha hw hc
  have hv := zero_of_stopped h.base hh hr he
  have hd' : 0 ≤ det g (X t,X t*r) := by
    rw [(zero_data h.base (right_ne_zero_of_mul hp'.ne') hv).2.2]
    have he' := mul_nonpos_of_nonneg_of_nonpos hp'.le hd
    rw [show s*X t*(s*E g r) = s^2*(X t*E g r) by ring,h.sq,one_mul] at he'
    linarith only [he']
  obtain ⟨v,hv⟩ := h.cuts _ hv hd'
  obtain ⟨m,_,hm⟩ := hv.scale
  have he' := mix (hm _ hp) (hm _ hq) ht
  rw [h.coord hp,h.coord hq,ha,hb] at he'
  simp only [wedge,Prod.fst_sub,Prod.snd_sub,X] at he'
  linarith only [he']

theorem Active.separate (r : ℝ) (hr : D g r = 0) (hd : s*E g r ≤ 0) :
    N.Sided (fun p => slope G p-r) := by
  let L := fun p => slope G p-r
  have hc (p : Space) (hp : p ∈ N.knots) : ContinuousAt L p :=
    (h.cont (N.knot_mem hp)).sub continuousAt_const
  have hn (p : Space) (hp : p ∈ N.knots) : L p ≠ 0 := by
    intro he
    have ht := (h.knot hp).2.2
    rw [sub_eq_zero.mp he] at ht
    exact hd.not_gt ht
  have hder {a b z} (e : N.Track a b z) (t : ℝ) :
      HasDerivAt (L ∘ z) ((z t).2*rate g (xval G (z t)) (slope G (z t))) t :=
    (h.urate e t).sub_const r
  have hf (a b z) (e : N.Track a b z) : Differentiable ℝ (L ∘ z) :=
    fun t => (hder e t).differentiableAt
  by_cases he : ∃ p ∈ N.support, slope G p = r ∧ rate g (xval G p) r ≤ 0
  · obtain ⟨p,hp,ha,hh⟩ := he
    apply N.sided_of_down hc hn hf
    intro i j z e t ht
    have ht' := sub_eq_zero.mp ht
    have hq := N.track_mem e t
    rw [(hder e t).deriv,ht']
    exact mul_neg_of_pos_of_neg (h.frame.pos _ hq)
      (lt_of_not_ge fun hb => h.chord hp hq hr hd ha ht' hh hb)
  apply N.sided_of_up hc hn hf
  intro i j z e t ht
  have ht' := sub_eq_zero.mp ht
  have hq := N.track_mem e t
  rw [(hder e t).deriv,ht']
  exact mul_pos (h.frame.pos _ hq) (lt_of_not_ge fun hv => he ⟨_,hq,ht',hv⟩)

theorem Active.impossible : False := by
  have he : N.Scalar (slope G) (fun r => s*D g r) := by
    refine ⟨fun t => ((deriv_D g t).const_mul s).differentiableAt,
      fun _ hp => h.cont (N.knot_mem hp),fun _ hp => mul_eq_zero_of_right _ (h.knot hp).2.1,
      ?_,fun _ _ _ e t => (h.urate e t).differentiableAt,fun _ _ _ e => h.mobile e,?_⟩
    · intro r hr hd
      rw [((deriv_D g r).const_mul s).deriv] at hd
      exact h.separate r ((mul_eq_zero.mp hr).resolve_left h.hn) hd
    intro a b z e t ht
    have hp := N.track_mem e t
    refine ⟨(z t).2^2*(s*xval G (z t)),
      mul_pos (sq_pos_of_pos (h.frame.pos _ hp)) (h.sign _ hp),?_⟩
    exact (h.second e t ht).congr_deriv (by
      linear_combination - (z t).2^2*xval G (z t)*D g (slope G (z t))*h.sq)
  exact he.impossible

end Chambers.Polar

namespace Chambers.Network
variable {f g : Coeff} {N : Network f} {G : Space → Plane}

theorem Cuts.impossible (hc : N.Cuts g G) (C : N.Chart g G)
    {p : Plane} (hv : vel g p = 0) (hd : 0 < det g p) : False := by
  obtain ⟨k,H,h₁,h₂,h₃,h₄,h₅⟩ := cuts_align C hc hv hd
  obtain ⟨s,hs,hs'⟩ := h₅.scale
  exact (show Polar.Active N k H s from ⟨h₁,h₂,h₃,h₄,hs,hs'⟩).impossible

end Chambers.Network