import HighLower261

/-! Varying the trace surplus at one root with the quartic
fixed. The shear protects the mark whose stability strengthens. -/
open Set
noncomputable section
namespace Chambers.Chart.Pair.Data
open Chambers.Affine Wheel
variable (a : Data) {s t : ℝ} {p : Plane}

def adjust (t : ℝ) := {a with d := t}
theorem shear (t : ℝ) : (a.adjust t).F = Tilt.move a.F (t-a.d) := by
  rw [Tilt.spec a.rectangular]
  funext i
  fin_cases i <;> simp [F,rect,adjust,P,Q,E,C,H,m]; ring
theorem continuous_d : Continuous (fun t => (a.adjust t).F) := by
  simp_rw [shear];exact (Tilt.cont a.F).comp (continuous_id.sub continuous_const)

theorem secure (h : a.Good) (hf : Free a.F) (ht : (a.adjust t).Good) (hz : vel a.F p = 0)
    (hs : 0 < p.2*(t-a.d)) : Blocked (a.adjust t).F p := by
  let g := (a.adjust t).F
  have hb : a.F 5 < 0 := by
    rcases (a.valid h).2 with hv|hv
    · exact (h.k.not_ge hv.2.1.le).elim
    exact hv.2
  intro K S hh
  have he : zeros (a.adjust t).F = zeros a.F := by rw [shear,Tilt.fixed]
  have ha := a.branch h hz
  have hd := ((a.adjust t).branch ht hh.web.zero).2
  have hu : 0 < handed (a.adjust t).F p*(t-a.d) := by
    rw [handed,Tilt.hand (a.adjust t).rectangular,mul_assoc];exact mul_pos hd hs
  refine hh.web.source_excluded hf.1 hf.2 he hd ⟨ha.1,mul_pos ha.2 hd,?_⟩
    (Tilt.separated a.rectangular h.k hb) ?_
  · intro q
    unfold vel;rw [shear,Tilt.sign,←mul_assoc]
    rw [shear] at hu
    exact mul_nonneg hu.le (sq_nonneg _)
  rw [shear] at hu ⊢
  exact Tilt.strict a.rectangular hb.ne hu

theorem center (h : a.Good) (hf : Free a.F) (hs : (a.adjust s).Good)
    (hw : (a.adjust s).Wall) (hl : 4*a.k*(a.A+a.B)*a.A*a.S (-a.A) ≤ s^2) :
    JoinedIn U a.F (a.adjust s).F := by
  have hz : a.adjust a.d = a := by simp [adjust]
  rcases le_total a.d s with hh|hh
  · have hv (t : ℝ) (ht : t ∈ Icc a.d s) : (a.adjust t).F ∈ U := by
      rcases ht.1.eq_or_lt with rfl|he
      · rw [hz];exact hf.1
      have hg : (a.adjust t).Good := by
        refine ⟨h.k,h.A,h.B,h.h,h.d.trans he,?_⟩
        exact hs.D.trans_le (sub_le_sub_left ht.2 _)
      have ha : (a.adjust t).Wall := by
        refine ⟨hw.pos,?_⟩
        exact hw.gap.trans_le (sub_le_sub_left (add_le_add_right ht.2 _) _)
      exact ((a.adjust t).free hg (a.secure h hf hg (a.left h) (mul_pos (a.ytL h) (sub_pos.mpr he)))
        ((a.adjust t).wall hg ha)).1
    have hj := Twin.interval a.continuous_d hh hv
    rwa [hz] at hj
  have hv (t : ℝ) (ht : t ∈ Icc s a.d) : (a.adjust t).F ∈ U := by
    rcases ht.2.eq_or_lt with rfl|he
    · rw [hz];exact hf.1
    have hg : (a.adjust t).Good :=
      ⟨h.k,h.A,h.B,h.h,hs.d.trans_le ht.1,h.D.trans_le (sub_le_sub_left ht.2 _)⟩
    have hb := hl.trans (pow_le_pow_left₀ hs.d.le ht.1 2)
    exact ((a.adjust t).free hg (nodal ((a.adjust t).nodeL hg hb))
      (a.secure h hf hg (a.right h) (mul_pos_of_neg_of_neg (a.ytR h) (sub_neg.mpr he)))).1
  have hj := (Twin.interval a.continuous_d hh hv).symm
  rwa [hz] at hj

end Chambers.Chart.Pair.Data
