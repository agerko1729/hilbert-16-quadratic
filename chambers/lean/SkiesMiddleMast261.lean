import SkiesMiddleRoof261

/-! Both secants through the finite saddle in the central well.
Their normal velocities factor into a multiple of the secant
and a constant multiple of the vertical velocity. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Chart Wheel Trine
structure Mast (w : Data) where
  a : ℝ
  b : ℝ
  σ : ℝ
  shape : a= -w.v ∧ b=w.A ∧ σ=1 ∨ a=w.A ∧ b= -w.v ∧ σ= -1

def lo (w : Data) : Mast w := ⟨-w.v,w.A,1,.inl ⟨rfl,rfl,rfl⟩⟩
def hi (w : Data) : Mast w := ⟨w.A,-w.v,-1,.inr ⟨rfl,rfl,rfl⟩⟩
def test (w : Data) := w.k*w.C-(w.k-1)*w.B

namespace Mast
variable {w : Data} (r : Mast w)
def edge (a b : ℝ) (q : Space) := q.1.1+(a+b)*q.2-a*b*q.1.2
def arc := edge w.B r.a
def alt := edge w.C r.b
def leg (x : Plane) := r.arc (x,1)
def branch (x : Plane) := r.alt (x,1)
def δ := w.m+w.k*w.C*r.b+(w.k-1)*w.B*r.a
def tick (q : Space) := -r.σ*r.δ*r.arc q
def gauge (x : Plane) := r.tick (x,1)+r.σ*r.δ^2*(x.2-1/w.B)
theorem delta_diff (w : Data) : (lo w).δ-(hi w).δ=(w.A+w.v)*test w := by unfold δ lo hi test;ring
theorem cArc : Continuous r.arc := by unfold arc edge;fun_prop
theorem cAlt : Continuous r.alt := by unfold alt edge;fun_prop
theorem cTick : Continuous r.tick := continuous_const.mul r.cArc
theorem cGauge : Continuous r.gauge := by unfold gauge tick arc edge;fun_prop
theorem cBranch : Continuous r.branch := by unfold branch alt edge;fun_prop
theorem one : r.σ=1 ∨ r.σ= -1 := r.shape.imp (fun h=>h.2.2) (fun h=>h.2.2)
theorem ne : r.σ≠0 := by rcases r.one with h|h <;> rw [h] <;> norm_num
theorem flow (q : Space) :
    Data.arcQ q=r.arc q*q.1.2+(q.2-w.B*q.1.2)*(q.2-r.a*q.1.2) := by unfold Data.arcQ arc edge;ring
theorem finite (q : Space) (hw : q.2≠0) : r.arc q=q.2*r.leg (affine q) := by
  unfold leg arc edge affine;dsimp;field_simp
theorem finiteJ (q : Space) (hw : q.2≠0) : r.tick q=q.2*r.tick (affine q,1) := by
  unfold tick;rw [r.finite q hw];unfold leg;ring

variable (h : w.Roots) {q : Space} {S : Set Space}
include h
theorem velo (q : Space) :
    hom w.f q.1 q.2=(w.k*r.arc q*r.alt q+(r.δ+w.B*r.a)*Data.arcQ q,Data.arcQ q) := by
  rw [h.high_move]
  unfold arc alt edge δ Data.arcSplit Data.arcBridge Data.arcQ Data.excess Data.phase Data.tilt₀
  rcases r.shape with ⟨ha,hb,_⟩|⟨ha,hb,_⟩ <;> rw [ha,hb] <;> congr 1 <;> ring
theorem fixed : r.leg w.s=0 := by rw [w.seat];unfold leg arc edge;dsimp;field_simp [h.posB.ne'];ring
theorem gauge_zero : r.gauge w.s=0 := by
  change -r.σ*r.δ*r.leg w.s+_=0
  rw [r.fixed h,w.seat];simp
theorem branch_s : 0<r.σ*r.branch w.s := by
  have he : w.B*r.branch w.s=(w.B-w.C)*(r.b-w.B) := by
    rw [w.seat];unfold branch alt edge;dsimp;field_simp [h.posB.ne'];ring
  apply pos_of_mul_pos_right _ h.posB.le
  rw [mul_left_comm,he]
  rcases r.shape with ⟨_,hb,hc⟩|⟨_,hb,hc⟩
  · rw [hb,hc,one_mul];exact mul_pos (sub_pos.mpr h.hB) (sub_pos.mpr h.hA)
  rw [hb,hc,neg_one_mul,neg_pos]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr h.hB) (sub_neg.mpr ((neg_neg_of_pos h.v).trans h.posB))
theorem gap (hy : 0<q.1.2) (hs : 0≤q.2) (hb : Gain.Z q<w.B) :
    0<r.σ*(q.2-r.a*q.1.2) := by
  rcases r.shape with ⟨ha,_,hc⟩|⟨ha,_,hc⟩
  · rw [ha,hc,one_mul];linarith only [hs,mul_pos h.v hy]
  rw [ha,hc,neg_one_mul,neg_pos,sub_neg]
  exact (div_lt_iff₀ hy).mp (hb.trans h.hA)
theorem main : 0<r.σ*r.leg w.q := by
  have he : w.C*r.leg w.q=(w.B-w.C)*(w.C-r.a) := by
    rw [w.zenith];unfold leg arc edge;dsimp;field_simp [h.hC.ne'];ring
  apply pos_of_mul_pos_right _ h.hC.le
  rw [mul_left_comm,he]
  rcases r.shape with ⟨ha,_,hc⟩|⟨ha,_,hc⟩
  · rw [ha,hc,one_mul,sub_neg_eq_add];exact mul_pos (sub_pos.mpr h.hB) (add_pos h.hC h.v)
  rw [ha,hc,neg_one_mul,neg_pos]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr h.hB) (sub_neg.mpr (h.hB.trans h.hA))
theorem ray (hS : Ribbon w.f w.q S) : ∃q∈S,0<r.σ*r.arc q := by
  obtain ⟨q,hq,t,ht,he⟩ := hS.ray (v:=(r.σ,0)) (by simp [r.ne])
  have ha : r.arc q=q.2*r.leg w.q+t*r.σ := by
    have hu := congrArg Prod.fst he
    have hv := congrArg Prod.snd he
    simp [Sense.vector] at hu hv
    unfold leg arc edge;dsimp
    linear_combination hu-w.B*r.a*hv
  refine ⟨q,hq,?_⟩
  rw [ha]
  linarith only [mul_nonneg (hS.mem hq).2 (r.main h).le,mul_pos ht (sq_pos_of_ne_zero r.ne)]
end Mast
end Chambers.Skies.Median