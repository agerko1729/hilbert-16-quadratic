import HighEnergy261
import HighUpper261

/-! The lower-mark exclusion is strict and persists at
positive complex height. -/
open Set
noncomputable section
namespace Chambers.Chart.Pair.Data
variable (a : Data) {z : ℝ → Space} {s : ℝ}

def score (p : Space) := a.height p-a.base a.B*Real.log (a.height p)+a.primitive (Real.log (x p))
def ramp (t y : ℝ) :=
  a.force t*(a.base t-a.base a.B)+a.defect t*a.base a.B*(y-a.base t)^2/(y*a.base t)

theorem score_rate (h : a.Good) (hw : a.Wall) (hz : Trajectory a.F z)
    (hy : (z s).1.2 < 0) (hu : 0 < (z s).2) (hr : a.face (z s) < 0) :
    HasDerivAt (a.score ∘ z) (-(z s).1.2*a.ramp (x (z s)) (a.height (z s))) s := by
  have ht := xpos hy hu
  have hh := a.height_pos hy hu hr
  have hb := a.base_pos h hw ht
  have hv := a.height_rate h hw hz hy hu
  have hk := (a.shift_rate hz hy).log ht.ne'
  have he := (a.primitive_rate h hw _).comp s hk
  apply ((hv.sub ((hv.log hh.ne').const_mul (a.base a.B))).add he).congr_deriv
  simp only [Function.comp_apply,Real.exp_log ht,rhs,ramp]
  field_simp
  unfold height Gain.W
  rw [←even]
  ring

theorem ramp_pos (h : a.Good) (hw : a.Wall) {t y : ℝ} (ht : 0 < t) (hy : 0 < y)
    (hv : t ≠ a.B ∨ y ≠ a.base t) : 0 < a.ramp t y := by
  have h₁ := a.defect_pos h hw ht
  have h₂ := a.base_pos h hw h.B
  have h₃ := a.base_pos h hw ht
  have h₄ : t ≠ a.B → 0 < a.force t*(a.base t-a.base a.B) := by
    intro hn
    have hg : 0 < a.k*a.S t/(t+a.rad) :=
      div_pos (mul_pos (zero_lt_one.trans h.k) (a.S_pos h t)) (add_pos ht hw.pos)
    rw [force,show a.k*(t-a.B)*a.S t/(t+a.rad) = (a.k*a.S t/(t+a.rad))*(t-a.B) by ring,mul_assoc]
    apply mul_pos hg
    rcases lt_or_gt_of_ne hn with he|he
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr he) (sub_neg.mpr (a.base_increasing h hw ht he))
    exact mul_pos (sub_pos.mpr he) (sub_pos.mpr (a.base_increasing h hw h.B he))
  unfold ramp
  by_cases he : t = a.B
  · have hn := sub_ne_zero.mpr (hv.resolve_left (not_not.mpr he))
    have hb : a.base t-a.base a.B = 0 := by rw [he,sub_self]
    rw [hb,mul_zero,zero_add];positivity
  exact add_pos_of_pos_of_nonneg (h₄ he) (by positivity)

theorem rises (h : a.Good) (hw : a.Wall) (hz : Trajectory a.F z)
    (hy : (z s).1.2 < 0) (hu : 0 < (z s).2) (hr : a.face (z s) < 0) :
    0 < deriv (a.score ∘ z) s := by
  rw [(a.score_rate h hw hz hy hu hr).deriv]
  refine mul_pos (neg_pos.mpr hy) (a.ramp_pos h hw (xpos hy hu) (a.height_pos hy hu hr) ?_)
  by_contra! he
  have hX : Gain.X a.F (z s) = 0 := by
    have hh := he.2
    unfold height Gain.W at hh
    rw [←even] at hh
    apply (mul_eq_zero.mp _).resolve_left (a.weight_pos (xpos hy hu)).ne'
    linarith only [hh]
  have hZ : Gain.Z (z s) = -a.B := by unfold x at he;linarith only [he.1]
  have hR : Gain.R a.F (Gain.Z (z s)) = 0 := by
    rw [hZ,(a.law _ (add_pos h.B hw.pos).ne').1];simp [force]
  exact hz.moving s (Gain.zero a.rectangular hy.ne hX hR)

theorem wall (h : a.Good) (hw : a.Wall) : Blocked a.F a.R := by
  intro K S hc
  have hs := a.face_side h hw hc
  rcases hc.witness with ⟨z,T,hz,_,rfl⟩|⟨N,hN,rfl⟩
  · have he : StrictMono (a.score ∘ z) :=
      strictMono_of_deriv_pos (fun s => a.rises h hw hz.toTrajectory
        (hs _ (mem_range_self s)).1 (hz.interior s) (hs _ (mem_range_self s)).2)
    have hb := he hz.pos
    simp [show z T = z 0 by simpa using hz.periodic 0] at hb
  exact a.wall_network h hw hN hs

end Chambers.Chart.Pair.Data
