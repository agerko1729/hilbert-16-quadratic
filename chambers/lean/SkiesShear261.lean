import SkiesObstruction261

/-! Sliding only the shear fixes the root configuration. The
comparison is strict at every oblique stationary direction. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Trine.Data
open Chambers.Affine Skies Wheel Chart
variable (w : Data)

def skew (t : ℝ) : Data := { w with d := w.d+t }
def rush (t : ℝ) := translated (-(w.skew (-t)).f) w.r

theorem skew_zero : w.skew 0=w := by simp [skew]
theorem skew_p (t : ℝ) : (w.skew t).p=w.p := rfl
theorem skew_r (t : ℝ) : (w.skew t).r=w.r := rfl
theorem skew_phase (t : ℝ) : (w.skew t).phase=w.phase+t := by unfold phase tilt₀ m N skew;ring
theorem skew_rate (t : ℝ) : (w.skew t).U₂ w.v=w.U₂ w.v-t := by unfold U₂ N skew;ring

namespace Roots
variable {w} (h : w.Roots) {t : ℝ} {K : Set Plane} {S : Set Space}
include h

theorem regular_roots : SimpleZeros w.f := h.one.simple_form _

theorem cp : w.f 5 < 0 := (h.chart.2.resolve_left fun ht => ht.2.1.not_gt (h.k_id.symm ▸ h.k)).2

theorem turn (t : ℝ) : (w.skew t).Roots := ⟨h.k,h.hA,h.hB,h.hC,h.v⟩

theorem tilt (t : ℝ) : (w.skew t).f=Tilt.move w.f t := by
  rw [Tilt.spec h.chart.1]
  unfold f F
  rw [(h.turn t).one.rectangle,h.one.rectangle]
  ext i
  fin_cases i <;> simp [rect,row,m,N,skew] <;> ring

theorem cRush : Continuous w.rush := by
  have hc : Continuous (fun t => -(w.skew (-t)).f) := by
    simp only [h.tilt]
    exact ((Tilt.cont w.f).comp continuous_neg).neg
  exact change_cont continuous_const continuous_const hc (fun t => (push (-w.f) w.r).nonsingular)

theorem signed_rush (t : ℝ) : Tests.Signed (field (w.rush t)) 0 (-1) := by
  have ht : Tests.Signed (field (-(-(w.skew (-t)).f))) w.r 1 := by
    rw [neg_neg,←w.skew_r (-t)]; exact (h.turn (-t)).signed_east
  exact signed_shift (signed_rev ht)

theorem rush_fixed (t : ℝ) : zeros (translated (-w.f) w.r) = zeros (w.rush t) := by
  ext p
  change vel _ _=0 ↔ vel _ _=0
  simp only [rush,shift_vel,Node.neg_vel,neg_eq_zero,h.tilt]
  exact (Set.ext_iff.mp (Tilt.fixed w.f (-t)) (p+w.r)).symm

theorem near_wedge (t : ℝ) (q : Plane) :
    wedge (vel (translated (-w.f) w.r) q) (vel (w.rush t) q) = t*(vel w.f (q+w.r)).2^2 := by
  simp only [rush,shift_vel,Node.neg_vel,h.tilt]
  unfold vel
  have he := Tilt.sign w.f (q+w.r) 1 (-t)
  unfold wedge at he ⊢
  simp only [Prod.fst_neg,Prod.snd_neg]
  linarith only [he]

theorem far_wedge (ht : 0<t) (v : Plane) (hy : v.2≠0) (ha : ang (w.rush t) v=0) :
    0 < wedge (hom (translated (-w.f) w.r) v 0) (hom (w.rush t) v 0) := by
  have hn (f : Coeff) : hom (-f) v 0 = -hom f v 0 := by rw [←neg_one_smul ℝ f,smul_hom,neg_one_smul]
  have hh := h.turn (-t)
  have he : ang (w.skew (-t)).f v=0 := by
    unfold ang rush at ha
    rw [shift_hom,hn] at ha
    unfold ang; simp only [Prod.fst_neg,Prod.snd_neg] at ha
    linarith only [ha]
  have hu := (Tilt.oblique hh.chart.1 he hy).1
  have hx : v.1≠0 := by intro he; simp [he,hh.cp.ne,hy] at hu
  have hv : (hom w.f v 0).2 ≠ 0 := by
    obtain ⟨_,_,ha,hb,hc⟩ := h.chart.1
    simpa [hom,ha,hb,hc] using mul_ne_zero hx hy
  simp only [rush,shift_hom,hn,h.tilt]
  have he := Tilt.sign w.f v 0 (-t)
  unfold wedge at he ⊢
  simp only [Prod.fst_neg,Prod.snd_neg]
  linarith only [he,mul_pos ht (sq_pos_of_ne_zero hv)]

theorem rush_inward (ht : 0<t) (H : Framed (translated (-w.f) w.r) K (extFrame Id2 (-w.r) '' S))
    (hy : ∀ q∈S, q.1.2<0) :
    Within (w.rush t) (translated (-w.f) w.r) K ∧ StrictEnd (w.rush t) (translated (-w.f) w.r) K := by
  constructor
  · intro p _
    rw [h.near_wedge]; exact mul_nonneg ht.le (sq_nonneg _)
  intro v hv he ha
  apply h.far_wedge ht v _ ha
  obtain ⟨d,hd,q,hq,hk⟩ := H.escape _ hv he
  have hh : q.2=0 := congrArg Prod.snd hk
  have hp := congrArg (fun x : Space => x.1.2) hk
  simp [ext_apply,act_id,hh] at hp
  exact (neg_of_mul_neg_right (hp.symm.trans_lt (hy q hq)) hd.le).ne

end Roots
end Chambers.Trine.Data
