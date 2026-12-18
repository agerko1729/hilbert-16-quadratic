import SkiesGain261

/-! The gain still strictly increases between two times at
zero trace. A moving trajectory cannot remain on the equality locus. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Trine.Data.Roots
open Chambers.Affine Chart Wheel
variable {w : Data} (h : w.Roots) {q : Space} {S : Set Space} {z : ℝ → Space}
  {i u c j : ℝ}
include h

theorem moves (hz : Trajectory w.f z) (hy : ∀ t, (z t).1.2 ≠ 0) : ∃ t, Gain.X w.f (z t) ≠ 0 := by
  by_contra! he
  have hr := (Gain.rate_X h.chart.1 hz (hy 0)).deriv
  rw [show Gain.X w.f ∘ z = fun _ => 0 from funext he,deriv_const,he 0] at hr
  have hv : Gain.R w.f (Gain.Z (z 0)) = 0 := by
    have := (mul_eq_zero.mp hr.symm).resolve_left (hy 0)
    linarith only [this]
  exact hz.moving 0 (Gain.zero h.chart.1 (hy 0) (he 0) hv)

theorem equatorial {N : Network w.f} (hm : N.Pivot w.r) (hq : q ∈ N.knots) : q.2 = 0 := by
  have hc : Ribbon w.f w.r N.support := .inr ⟨_,hm,rfl⟩
  have hs := N.isSaddle hq
  rcases hs.2.2 with ⟨hw,hd⟩|⟨hw,_⟩
  · have he := h.alone (finite_zero hw.ne' hs.2.1).2
      (div_nonpos_of_nonpos_of_nonneg (h.rot₂ hc (N.knot_mem hq)).le hw.le)
    rw [he] at hd
    exact (hd.not_gt hm.pos).elim
  exact hw


theorem increases (hz : Trajectory w.f z) (hy : ∀ t, 0 < i*(z t).1.2)
    (hw : ∀ t, 0 < (z t).2) (hc : 0 < c) (hu : 0 < u)
    (hb : ∀ t, u*(Gain.Z (z t)-j)^2 ≤ Gain.test w.f c (Gain.Z (z t))) :
    let G := fun t => i*Gain.gain w.f c (z t)
    Monotone G ∧ ¬∃ v, ∀ t, G t=v := by
  let G := fun t => i*Gain.gain w.f c (z t)
  let P := fun t => (i*(z t).1.2)*c^2*Real.exp (Gain.E w.f c (z t))
  have hp (t : ℝ) : 0 < P t := mul_pos (mul_pos (hy t) (sq_pos_of_pos hc)) (Real.exp_pos _)
  have hh (t : ℝ) := right_ne_zero_of_mul (hy t).ne'
  have hr (t : ℝ) : Gain.Z (z t) ≠ 0 := div_ne_zero (hw t).ne' (hh t)
  have ht (t : ℝ) : 0 ≤ Gain.test w.f c (Gain.Z (z t)) :=
    (mul_nonneg hu.le (sq_nonneg _)).trans (hb t)
  have hd (t : ℝ) : HasDerivAt G (P t*Gain.test w.f c (Gain.Z (z t))*Gain.W w.f (z t)^2) t :=
    ((Gain.rate c h.chart.1 (h.k_id.symm ▸ h.k) hz (hh t) (hw t).ne').const_mul i).congr_deriv
      (by unfold P;ring)
  refine ⟨monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv.symm ▸ mul_nonneg (mul_nonneg (hp t).le (ht t)) (sq_nonneg _)),?_⟩
  rintro ⟨v,hv⟩
  have hj (t : ℝ) (hx : Gain.X w.f (z t) ≠ 0) : Gain.Z (z t)=j := by
    by_contra hn
    have he := (hd t).deriv
    rw [show G = fun _ => v from funext hv,deriv_const] at he
    have hs : 0 < Gain.H w.f (Gain.Z (z t)) := Real.rpow_pos_of_pos (sq_pos_of_ne_zero (hr t)) _
    have hk := (mul_pos hu (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))).trans_le (hb t)
    exact (mul_pos (mul_pos (hp t) hk) (sq_pos_of_ne_zero (mul_ne_zero hs.ne' hx))).ne he
  obtain ⟨t,ht⟩ := h.moves hz hh
  have hc' := (Gain.rate_X h.chart.1 hz (hh t)).continuousAt.eventually_ne ht
  have he : Gain.Z ∘ z =ᶠ[𝓝 t] fun _ => j := hc'.mono hj
  have hn := (h.dZ (hz.ode t) (hh t)).deriv
  rw [he.deriv_eq,deriv_const] at hn
  exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (hh t)) ht) (hr t)) hn.symm

theorem high (hS : Ribbon w.f w.p S) : w.d < 0 := by
  by_contra! hd
  obtain ⟨c,hc,u,hu,ht⟩ := h.award₁
  have hk : 1 < w.f 3 := h.k_id.symm ▸ h.k
  apply hS.no_increase (L:=fun a => 1*Gain.gain w.f c a)
    (fun q hq => continuousAt_const.mul (Gain.cont c hk (h.rot₁ hS hq).ne'))
  intro z hz hs
  have hy (t : ℝ) := h.rot₁ hS (hs t)
  have h₁ (t : ℝ) := h.floor hS (hs t)
  have hw (t : ℝ) : 0 < (z t).2 := (div_pos_iff_of_pos_right (hy t)).mp (h.posB.trans_le (h₁ t))
  exact h.increases hz (fun t => mul_pos zero_lt_one (hy t)) hw hc hu
    (fun t => (le_add_of_nonneg_left hd).trans (ht _ (h₁ t)))

theorem low (hS : Ribbon w.f w.r S) : 0 < w.U₂ w.v := by
  by_contra! hd
  obtain ⟨c,hc,u,hu,ht⟩ := h.award₂
  have hk : 1 < w.f 3 := h.k_id.symm ▸ h.k
  have hi (z : ℝ → Space) (hz : Trajectory w.f z) (hs : ∀ t, z t ∈ S)
      (hw : ∀ t, 0 < (z t).2) :
      Monotone (fun t => -1*Gain.gain w.f c (z t)) ∧ ¬∃ v, ∀ t, -1*Gain.gain w.f c (z t)=v := by
    have hy (t : ℝ) := h.rot₂ hS (hs t)
    apply h.increases (i:= -1) (j:= -w.v) hz (fun t => by simpa using neg_pos.mpr (hy t)) hw hc hu
    intro t
    have h₁ : 0 < -Gain.Z (z t) := neg_pos.mpr (div_neg_of_pos_of_neg (hw t) (hy t))
    have he := ht _ h₁
    rw [neg_neg] at he
    linarith only [he,hd]
  rcases hS with ⟨z,_,hz,_,rfl⟩|⟨N,hm,rfl⟩
  · obtain ⟨hm,hn⟩ := hi z hz.toTrajectory mem_range_self hz.interior
    have he (a b : ℝ) : -1*Gain.gain w.f c (z a) ≤ -1*Gain.gain w.f c (z b) := by
      obtain ⟨d,hd,he⟩ := hz.periodic.exists_mem_Ioc hz.pos b a
      rw [he]; exact hm hd.1.le
    exact hn ⟨_,fun t => le_antisymm (he t 0) (he 0 t)⟩
  have hc' : Ribbon w.f w.r N.support := .inr ⟨_,hm,rfl⟩
  have hy := Gain.sided (N:=N) h.chart.1 ((w.param 1).trans_ne one_ne_zero) hk
  obtain ⟨q,hq,hw,_⟩ := Gain.meets hm hy
  rcases hq with hq|⟨a,b,z,e,s,rfl⟩
  · exact hw.ne' (h.equatorial hm hq)
  obtain ⟨ha,hn⟩ := hi z e.orbit (N.track_mem e) (e.orbit.height_pos hw)
  have hl {v : Filter ℝ} {p : Space} (hp : p ∈ N.knots) (hz : Tendsto z v (𝓝 p)) :
      Tendsto (fun t => -1*Gain.gain w.f c (z t)) v (𝓝 (-1*(-1))) := by
    have hr := ((Gain.cont c hk (h.rot₂ hc' (N.knot_mem hp)).ne).tendsto.comp hz).const_mul (-1)
    rwa [Gain.equator c hk (h.equatorial hm hp)] at hr
  exact hn ⟨_,fun s => le_antisymm
    (ge_of_tendsto (hl e.right e.stop) ((eventually_ge_atTop s).mono fun _ h => ha h))
    (le_of_tendsto (hl e.left e.start) ((eventually_le_atBot s).mono fun _ h => ha h))⟩

end Chambers.Trine.Data.Roots
