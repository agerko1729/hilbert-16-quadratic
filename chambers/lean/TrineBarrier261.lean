import TrineLower261

/-! The strict barrier puts every allowed stationary endpoint
at infinity on the attracting branch for the height coordinate.
A saddle circuit cannot leave this branch into the affine plane. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Trine.Data
open Chambers.Affine Chart Wheel
variable {w : Data} {j : ℝ}

def Barrier (w : Data) (j : ℝ) := 0 < j ∧ ∀ v ≥ (0:ℝ), w.cut j v < 0

namespace Good
variable (h : w.Good) {q : Space} {M : Set Space}
include h

theorem guarded (hb : w.Barrier j) (hc : Ribbon w.f w.r M) (hq : q ∈ M) : 0 < w.W q+j := by
  have he := h.half hc hb.1 (i:= -1) (by norm_num) (fun v hv => by rw [neg_one_mul]; exact neg_pos.mpr (hb.2 _ hv)) hq
  linarith only [he]

theorem stationary (hy : 0 < y q) (hv : 0 ≤ Z q) (he : compact w.f q = 0) :
    w.α (Z q)*w.W q^2+w.U₂ (Z q)*w.W q+w.g (Z q) = 0 := by
  have hh : HasDerivAt (fun _ : ℝ => q) (compact w.f q) 0 := by rw [he];exact hasDerivAt_const _ _
  have hm := (h.dw (z:=fun _ => q) (t:=0) hh hy.ne' hv).deriv
  change deriv (fun _ : ℝ => w.W q) 0 = _ at hm
  rw [deriv_const] at hm
  exact (mul_eq_zero.mp hm.symm).resolve_left hy.ne'

theorem pole_pos (hb : w.Barrier j) (hc : Ribbon w.f w.r M) (hq : q ∈ M)
    (hv : Z q = 0) (hm : compact w.f q = 0) : 0 < X q := by
  have hd := h.stationary (h.lower hc hq).1 (h.lower hc hq).2 hm
  have he := hb.2 0 le_rfl
  rw [hv] at hd
  rw [←w.eval] at he
  have hh := h.guarded hb hc hq
  have ha := h.α_pos (v:=0) le_rfl
  have hg : w.g 0 < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h.posK (sub_neg.mpr h.v)) (by simpa using h.posA)
  have hu : 0 < w.W q := by
    by_contra! hu
    have ha' := mul_nonpos_of_nonneg_of_nonpos (mul_pos (mul_pos ha hb.1) hh).le hu
    have hg' := mul_neg_of_neg_of_pos hg hh
    have he' := mul_nonneg_of_nonpos_of_nonpos he.le hu
    have hd' := congrArg (fun a : ℝ => j*a) hd
    linarith only [ha',hg',he',hd']
  exact (div_pos_iff_of_pos_right (h.s_pos (h.lower hc hq).2)).mp hu

theorem equatorial {N : Network w.f} (hm : N.Pivot w.r) (hq : q ∈ N.knots) : q.2 = 0 := by
  have hc : Ribbon w.f w.r N.support := .inr ⟨_,hm,rfl⟩
  have hs := N.isSaddle hq
  rcases hs.2.2 with ⟨hw,hd⟩|⟨hw,_⟩
  · have he := h.alone (finite_zero hw.ne' hs.2.1).2
      (div_nonpos_of_nonpos_of_nonneg (h.rot₂ hc (N.knot_mem hq)).le hw.le)
    rw [he] at hd
    exact (hd.not_gt hm.pos).elim
  exact hw

theorem inward_only (hb : w.Barrier j) {N : Network w.f} (hm : N.Pivot w.r) : False := by
  have hc : Ribbon w.f w.r N.support := .inr ⟨_,hm,rfl⟩
  obtain ⟨q,hq,hw,_⟩ := h.rightward hc
  have hw' : 0 < q.2 := by
    rcases (hc.mem hq).2.eq_or_lt with he|he
    · simp [Z,Gain.Z,←he] at hw
    exact he
  rcases hq with hq|⟨a,b,z,e,t,rfl⟩
  · exact hw'.ne' (h.equatorial hm hq)
  have hy (s : ℝ) := (h.lower hc (N.track_mem e s)).1
  have hv (s : ℝ) : 0 < Z (z s) :=
    neg_pos.mpr (div_neg_of_pos_of_neg (e.orbit.height_pos hw' s) (neg_pos.mp (hy s)))
  have ha := N.knot_mem e.left
  have hya := (h.lower hc ha).1.ne'
  have hza : Z a = 0 := by simp [Z,Gain.Z,h.equatorial hm e.left]
  have hh := h.pole_pos hb hc ha hza (N.isSaddle e.left).2.1
  have hlim : Tendsto (Z ∘ z) atBot (𝓝 0) := hza ▸ (cZ' hya).tendsto.comp e.start
  obtain ⟨u,hu⟩ := eventually_atBot.mp (((cX' hya).tendsto.comp e.start).eventually (lt_mem_nhds hh))
  have hd (s : ℝ) := h.dz (e.orbit.ode s) (hy s).ne'
  have he : AntitoneOn (Z ∘ z) (Iic u) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iic u)
      (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
    intro s hs
    rw [(hd s).deriv]
    exact (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (hy s)) (hu s (show s ∈ Iic u from interior_subset hs))) (hv s)).le
  exact (hv u).not_ge (ge_of_tendsto hlim ((eventually_le_atBot u).mono fun s hs => he (show s ∈ Iic u from hs) (mem_Iic.mpr le_rfl) hs))

theorem nonedge (hb : w.Barrier j) (hc : Ribbon w.f w.r M) (hq : q ∈ M) : 0 < Z q := by
  have hy := h.rot₂ hc hq
  rcases hc with ⟨z,_,hz,_,rfl⟩|⟨_,hm,_⟩
  · obtain ⟨t,rfl⟩ := hq
    exact neg_pos.mpr (div_neg_of_pos_of_neg (hz.interior t) hy)
  exact (h.inward_only hb hm).elim

end Good
end Chambers.Trine.Data