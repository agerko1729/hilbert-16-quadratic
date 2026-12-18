import ShiftOpp261

/-! Reverse time and the ordinate to reduce an outward sink comparison
to an outward source comparison. -/
open Set
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine Wheel
variable {a : Pair} {i e t : ℝ}

def swing (a : Pair) := { a with μ := -a.μ, β := -a.β }

theorem swivel (a : Pair) (e : ℝ) : a.swing.form (-e) = Chambers.reflect (-a.form e) := by
  funext i;fin_cases i <;> simp [form,swing,Chambers.reflect]

theorem swing_rate (a : Pair) (e i : ℝ) : tr (a.swing.form (-e)) (i,0) = -tr (a.form e) (i,0) := by
  simp [rate,swing];ring

theorem swing_push (a : Pair) (e : ℝ) : Pushes mirror2 0 (-a.form e) (a.swing.form (-e)) := by
  rw [swivel];exact mirror_push _

theorem unmoved (i : ℝ) : act mirror2 (i,0)+0=(i,0) := by simp [mirror2_apply,flipY]

theorem RailData.swing (h : a.RailData) : a.swing.RailData := by
  refine ⟨h.good,neg_ne_zero.mpr h.skew,?_,?_⟩
  · simpa [Pair.cross,Pair.swing] using h.cross
  have hd : Chambers.delta (a.swing.form 0)=Chambers.delta (a.form 0) := by
    simp [Chambers.delta,Binary.delta,Pair.swing,form];ring
  exact hd.trans_ne h.delta

theorem RailData.sink (h : a.RailData) (hi : i^2=1) (ht : t<e) (hu : a.form e ∈ U)
    (hs : tr (a.form e) (i,0)<0) (hn : ¬occupied (a.form e) (i,0)) :
    Absent (a.form t) (i,0) := by
  have h₁ := a.swing_push e
  have h₂ := a.swing_push t
  have he' := h₁.regular.mpr ((neg_U _).2 hu)
  have hn' : ¬occupied (a.swing.form (-e)) (i,0) := by
    rw [occupied_iff,←unmoved i,←h₁.sizes_eq,←sizes_neg,←occupied_iff]
    exact hn
  have hm := h.swing.outward hi (neg_lt_neg ht) he' (by rw [swing_rate];exact neg_pos.mpr hs) hn'
  refine ⟨fun hf => ?_,fun ha => hm.none (unmoved i ▸ ha.rev.push h₂)⟩
  apply Safe.rev
  apply Safe.pull h₂
  rw [unmoved]
  apply hm.safe
  rw [Node.Focus,trace_jac,determinant_jac] at hf ⊢
  rw [←unmoved i,(h₂.eigenvalues _).1,(h₂.eigenvalues _).2,Node.neg_tr,Node.neg_det,neg_sq]
  exact hf
end Chambers.Twin.Pair