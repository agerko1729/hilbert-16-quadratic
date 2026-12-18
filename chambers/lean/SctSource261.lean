import SctTransfer261

/-! Generic neutral exclusion for a robust upper source.
    The oblique remaining case is a below-root test in
    reversed time. -/
open Set
noncomputable section
namespace Chambers.Sct
open FourCycles (DoubleParams Params)
open FourCycles.Oblique
open Perturb (coefficients)
open Tests (Robust Clean)
variable {m : Plane} {b : RChart} {p : Params}

theorem range_model (h : p.indefinite) : Range (FourCycles.Saddle.chart p) :=
  ⟨h.2.2.1,h.2.2.2,h.2.1,div_pos h.1 (by linarith only [h.2.2.1])⟩

theorem regular_model (hp : p.indefinite) (he : p.field.eval m=0)
    (hy : 0<m.2) (ht : 0<p.field.trace m) : Stable p.field m := by
  by_cases hm : m∈p.field.marks
  swap
  · intro _ G hi _ _ h _
    exact hm ⟨G,Ascend.strong_orbit h.1 he (FourCycles.Saddle.chart p).hor_T ht.ne' hi⟩
  have H := p.saddleRange_of_cases (.inl hp)
  have ha : p.α < 0 := by
    rcases Params.sign_of_upper_mark H hy hm with ⟨h,_⟩|⟨h,_⟩|⟨_,h⟩
    · exact (ht.not_gt h).elim
    · exact (ht.ne' h).elim
    exact h
  by_cases hc : p.q < 1/3 ∨ p.k/(1+p.q) ≤ p.A ∨ c p (plus p) ≤ 0 ∨ p.t ≤ p.A*plus p
  · intro hr
    refine clean_fold ((range_model hp).near one_ne_zero hy ht) (by norm_num : (-1:ℝ)≠0) ?_ he hy hr
    intro x hx hh hd
    rw [neg_one_mul,neg_neg_iff_pos]
    exact ChamberInputs.source_curvature hp ha hc he hy hx hh hd
  push Not at hc
  obtain ⟨_,_,hc,hr⟩ := hc
  obtain ⟨h₁,h₂⟩ := plus_high hp hc
  let d : FourCycles.Definite.Direction p :=
    ⟨plus p,hp.1,hp.2.2.1,FourCycles.Saddle.k_pos p hp,(plus_large hp).2.2,hc,zero_lt_one.trans h₁,h₂.ne'⟩
  obtain ⟨Γ,hΓ⟩ := hm
  obtain ⟨w,hv,hQ,hL,_,hV,⟨hy,hK⟩,_⟩ := ChamberInputs.small_oblique d H hy hΓ ht ha hr h₁ h₂
  apply Stable.oblique d
  apply Stable.both w
  have ht' : w.params.field.trace (w.change.map (d.change.map m))≠0 := by
    rw [w.trace]
    change (FourCycles.Oblique.raw p d.r).field.trace ((rawChange p d.r d.root d.det.ne').map m)/_≠0
    rw [raw_apply,raw_trace _ _ d.det.ne']
    exact div_ne_zero ht.ne' (mul_ne_zero (neg_ne_zero.mpr w.B_ne) w.hr.ne')
  exact Damp.below_clean hv hQ hL hV (w.change.equilibrium (d.change.equilibrium he)) hy hK ht'

theorem Range.stable (h : Range b) (hb : b.B≠0) (he : b.field.eval m=0)
    (hy : 0<m.2) (ht : 0<b.field.trace m) : Stable b.field m := by
  rcases lt_or_gt_of_ne hb with hb|hb
  · by_cases hv : b.HasOrbit m
    swap;exact fun _ _ hs _ _ hr _ => hv ⟨_,hr.1,hs⟩
    obtain ⟨G,hG,hS⟩ := hv
    obtain ⟨w⟩ := h.neg_roots hb hy hG hS
    apply Stable.both w
    have hy' : 0<(w.change.map m).2 := by rw [w.ordinate];exact div_pos hy w.hr
    have ht' : w.params.field.trace (w.change.map m)≠0 := by
      rw [w.trace];exact div_ne_zero ht.ne' (mul_ne_zero (neg_ne_zero.mpr w.B_ne) w.hr.ne')
    exact Damp.mid_clean (h.reg w) h.pos h.small (h.score w) (w.change.equilibrium he) hy' ht'
  obtain ⟨w⟩ := h.pos_roots hb
  apply Stable.roots w
  apply regular_model (h.indefinite w) (w.change.equilibrium he) (Tests.Roots.mot w hy)
  rw [Tests.Roots.scalar];exact mul_pos (inv_pos.mpr (mul_pos hb w.hs)) ht

end Chambers.Sct
