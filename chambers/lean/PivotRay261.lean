import PivotTurn261

/-! Each ray from the focus meets the compactified network. A missed
ray would allow a global strictly increasing angular coordinate. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Sense
open Chambers.Affine
local notation "R" => Chambers.Affine.sq

def length (v u : Plane) := Real.sqrt (R v*R u)
def gap (v u : Plane) := length v u - Collar.dot v u
def stereographic (v u : Plane) := -wedge v u / gap v u

theorem length_sq (v u : Plane) : length v u ^2 = (wedge v u)^2+(Collar.dot v u)^2 := by
  unfold length
  rw [Real.sq_sqrt (mul_nonneg (Collar.nonneg _) (Collar.nonneg _))]
  unfold wedge Affine.sq Collar.dot
  ring

theorem gap_pos {v u : Plane} (hn : v ≠ 0) (hu : u ≠ 0) (h : ¬∃ s : ℝ, 0 < s ∧ u = s • v) :
    0 < gap v u := by
  have ht : 0 < length v u := Real.sqrt_pos.mpr (mul_pos (sq_pos hn) (sq_pos hu))
  have hs := length_sq v u
  by_contra! he
  unfold gap at he
  have hm : wedge v u = 0 := by
    have hh := mul_self_le_mul_self ht.le (sub_nonpos.mp he)
    nlinarith only [hh,hs]
  obtain ⟨s,hs⟩ := Equator.proportional hn hm
  refine h ⟨s,?_,hs⟩
  have hh : 0 < Collar.dot v u := ht.trans_le (sub_nonpos.mp he)
  have h₁ : Collar.dot v u = s*R v := by simp [hs,Collar.dot,Affine.sq]; ring
  rw [h₁] at hh
  exact (mul_pos_iff_of_pos_right (sq_pos hn)).mp hh

theorem stereo_cont {v u : Plane} (hn : gap v u ≠ 0) : ContinuousAt (stereographic v) u := by
  have hc : Continuous (gap v) := by unfold gap length Collar.dot Affine.sq; fun_prop
  exact (show Continuous (fun u => -wedge v u) by unfold wedge; fun_prop).continuousAt.div
    hc.continuousAt hn

theorem stereo_rate {u : ℝ → Plane} {v : Plane} {a b s : ℝ}
    (he : HasDerivAt u (a • u s + b • perp (u s)) s)
    (hv : v ≠ 0) (hu : u s ≠ 0) (hg : gap v (u s) ≠ 0) :
    HasDerivAt (stereographic v ∘ u) (b*length v (u s)/gap v (u s)) s := by
  have hp : 0 < R v*R (u s) := mul_pos (sq_pos hv) (sq_pos hu)
  have hs : 0 < length v (u s) := Real.sqrt_pos.mpr hp
  have hW : HasDerivAt (fun t => wedge v (u t))
      (a*wedge v (u s)+b*Collar.dot v (u s)) s :=
    (bracket (hasDerivAt_const s v) he).congr_deriv (by simp [wedge,Collar.dot,perp]; ring)
  have hd : HasDerivAt (fun t => Collar.dot v (u t))
      (a*Collar.dot v (u s)-b*wedge v (u s)) s := by
    have hx := he.hasFDerivAt.fst.hasDerivAt
    have hy := he.hasFDerivAt.snd.hasDerivAt
    exact ((hx.const_mul v.1).add (hy.const_mul v.2)).congr_deriv
      (by simp [wedge,Collar.dot,perp]; ring)
  have hr : HasDerivAt (fun t => R v*R (u t)) (2*a*(R v*R (u s))) s :=
    ((rrule he).const_mul (R v)).congr_deriv (by simp [Collar.dot,Affine.sq,perp]; ring)
  have hl : HasDerivAt (length v ∘ u) (a*length v (u s)) s := by
    apply (hr.sqrt hp.ne').congr_deriv
    change 2*a*(R v * R (u s))/(2*length v (u s)) = _
    field_simp
    rw [show length v (u s)^2 = R v * R (u s) from Real.sq_sqrt hp.le]
    ring
  have hg' : HasDerivAt (gap v ∘ u) (a*gap v (u s)+b*wedge v (u s)) s :=
    (hl.sub hd).congr_deriv (by unfold gap; ring)
  apply ((hW.neg).div hg' hg).congr_deriv
  simp only [Function.comp_apply,Pi.neg_apply]
  field_simp
  unfold gap
  linear_combination -b * length_sq v (u s)

end Chambers.Sense

namespace Chambers.Network
open Chambers.Affine Chambers.Sense
variable {f : Coeff} {N : Network f} {p v : Plane}

theorem strict_no (N : Network f) (F : Space → ℝ) (hc : ∀ q ∈ N.knots, ContinuousAt F q)
    (h : ∀ a b z, N.Track a b z → StrictMono (F ∘ z)) : False := by
  obtain ⟨q,hq⟩ := N.inhabit
  have ha {a b} (e : graphOn f N.knots a b) : F a < F b := by
    obtain ⟨z,hz⟩ := N.witness e
    have ht := h _ _ _ hz
    have h₁ : F a ≤ F (z 0) := le_of_tendsto ((hc _ hz.left).tendsto.comp hz.start)
      ((eventually_lt_atBot 0).mono fun t h => (ht h).le)
    have h₂ : F (z 1) ≤ F b := ge_of_tendsto ((hc _ hz.right).tendsto.comp hz.stop)
      ((eventually_gt_atTop 1).mono fun t h => (ht h).le)
    exact (h₁.trans_lt (ht zero_lt_one)).trans_le h₂
  have hb {b} (he : Relation.TransGen (graphOn f N.knots) q b) : F q < F b := by
    induction he with
    | single e => exact ha e
    | tail _ e ih => exact ih.trans (ha e)
  exact lt_irrefl _ (hb (N.go _ hq _ hq))

theorem Pivot.ray (h : N.Pivot p) (hv : v ≠ 0) :
    ∃ q ∈ N.support, ∃ t : ℝ, 0 < t ∧ vector p q = t • v := by
  by_contra! hn
  let F := fun q => sense f p * stereographic v (vector p q)
  have hg (q : Space) (hq : q ∈ N.support) : 0 < gap v (vector p q) :=
    gap_pos hv (h.vector_ne hq) (fun ⟨t,ht,he⟩ => hn _ hq t ht he)
  have hc : Continuous (vector p) := by unfold vector; fun_prop
  apply N.strict_no F (fun q hq =>
    continuousAt_const.mul ((stereo_cont (hg _ (N.knot_mem hq)).ne').comp hc.continuousAt))
  intro a b z e
  apply strictMono_of_deriv_pos
  intro t
  have hq := N.track_mem e t
  have hu := h.vector_ne hq
  have ht := stereo_rate (u:=vector p ∘ z) (orbit e.orbit h.zero hu) hv hu (hg _ hq).ne'
  have he : HasDerivAt (F ∘ z)
      ((sense f p*speed f p (z t)) / Affine.sq (vector p (z t)) *
        length v (vector p (z t)) / gap v (vector p (z t))) t :=
    (ht.const_mul (sense f p)).congr_deriv (by simp only [Function.comp_apply,β]; ring)
  rw [he.deriv]
  exact div_pos (mul_pos (div_pos (h.turning e t) (sq_pos hu))
    (Real.sqrt_pos.mpr (mul_pos (sq_pos hv) (sq_pos hu)))) (hg _ hq)

end Chambers.Network