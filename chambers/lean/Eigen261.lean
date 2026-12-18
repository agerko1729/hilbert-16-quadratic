import Depth261

/-! Around a repeated real eigenvalue an eigenline can be tilted
slightly to give a strict one-way crossing outside the Lyapunov collar.
At an invariant eigenline the linear obstruction vanishes to second
order while the angular leading term has a simple zero. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Collar
open Chambers.Affine

def rotation (f : Coeff) (p v : Plane) := wedge v (act (jac f p) v)
def Strong (f : Coeff) (p v : Plane) : Prop :=
  0 < ang f v ∧ (rotation f p v)^2 * energy f p v < (ang f v)^2 * radius f p

variable {f : Coeff} {p v : Plane}

theorem sweep (hv : vel f p = 0) (v : Plane) (t : ℝ) :
    wedge v (vel f (p+t • v)) = t*rotation f p v+t^2*ang f v := by
  rw [expansion,hv,zero_add]
  simp [wedge,rotation,ang,hom,act]
  ring

theorem Strong.nonzero (h : Strong f p v) : v ≠ 0 := by
  intro he
  have := h.1
  simp [he,ang] at this

theorem Strong.cross (h : Strong f p v) (hv : vel f p = 0) (hd : 0 < det f p) {q : Plane}
    (hq : radius f p ≤ energy f p (q-p)) (hh : wedge v (q-p) = 0) :
    0 < wedge v (vel f q) := by
  obtain ⟨t,ht⟩ := Equator.proportional h.nonzero hh
  have he : 0 < energy f p v := (mul_pos hd (sq_pos h.nonzero)).trans_le (lower _ _ _)
  rw [ht,energy_scale] at hq
  have hs := h.2.trans_le (mul_le_mul_of_nonneg_left hq (sq_nonneg _))
  have ht' : (rotation f p v)^2 < (t*ang f v)^2 := by
    apply (mul_lt_mul_iff_left₀ he).mp
    linarith only [hs]
  have hk : q = p+t • v := by rw [←ht]; abel
  rw [hk,sweep hv]
  apply (mul_pos_iff_of_pos_left h.1).mp
  nlinarith only [ht',sq_nonneg (rotation f p v+t*ang f v)]

theorem strong_orient (hd : 0 < det f p)
    (hv : rotation f p v ^2 * energy f p v < ang f v ^2 * radius f p) :
    ∃ w, Strong f p w := by
  have hn : ang f v ≠ 0 := by
    intro he
    have h₀ := (mul_nonneg hd.le (nonneg v)).trans (lower f p v)
    rw [he] at hv
    nlinarith only [hv,mul_nonneg (sq_nonneg (rotation f p v)) h₀]
  rcases lt_or_gt_of_ne hn with h|h
  · have ha : ang f (-v) = -ang f v := by simp [ang,hom]; ring
    have hr : rotation f p (-v) = rotation f p v := by simp [rotation,act_neg,wedge]
    have he : energy f p (-v) = energy f p v := by simpa using energy_scale f p v (-1)
    exact ⟨-v,by rw [ha]; exact neg_pos.mpr h,by simpa [ha,hr,he] using hv⟩
  exact ⟨v,h,hv⟩

private theorem real_eigen (M : Matrix2) (h : 4*determinant M ≤ trace M^2) :
    ∃ v, v ≠ 0 ∧ wedge v (act M v) = 0 := by
  by_cases ha : M.2.1 = 0
  · exact ⟨(0,1),by simp,by simp [wedge,act,ha]⟩
  let u := Real.sqrt (trace M^2-4*determinant M)
  have hu : u^2 = trace M^2-4*determinant M := Real.sq_sqrt (sub_nonneg.mpr h)
  refine ⟨(2*M.2.1,M.2.2-M.1.1+u),?_,?_⟩
  · intro he
    exact mul_ne_zero (by norm_num) ha (congrArg Prod.fst he)
  unfold trace determinant wedge at hu
  unfold wedge act
  linear_combination -M.2.1*hu

theorem eigen (h : 4*det f p ≤ tr f p^2) : ∃ v, v ≠ 0 ∧ rotation f p v = 0 := by
  apply real_eigen (jac f p)
  rwa [determinant_jac,trace_jac]

theorem double_eigen (h : 4*det f p = tr f p^2) (he : rotation f p v = 0)
    (w : Plane) (t : ℝ) : rotation f p (v+t • w) = t^2 * rotation f p w := by
  let M := jac f p
  have hd : trace M^2-4*determinant M = 0 := by
    unfold M
    rw [trace_jac,determinant_jac,h,sub_self]
  have hi : (wedge v (act M w)+wedge w (act M v))^2 =
      4*wedge v (act M v)*wedge w (act M w) + (trace M^2-4*determinant M)*(wedge v w)^2 := by
    unfold trace determinant wedge act
    ring
  change wedge v (act M v) = 0 at he
  rw [he,hd] at hi
  have hi' : wedge v (act M w)+wedge w (act M v) = 0 := by simpa using hi
  change wedge (v+t • w) (act M (v+t • w)) = t^2*wedge w (act M w)
  simp only [wedge,act,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at *
  linear_combination he+t*hi'

theorem angular (f : Coeff) (v : Plane) (t : ℝ) :
    ang f (v+t • perp v) = ang f v +
      t*(turn f v + t*dang f (perp v) v + t^2*ang f (perp v)) := by
  simp [dang,turn,ang,perp,hom]
  ring

theorem repeated (hi : ¬ badInfinity f) (hd : 0 < det f p)
    (he : 4*det f p = tr f p ^2) : ∃ v, Strong f p v := by
  have ht : tr f p ≠ 0 := by intro h; rw [h] at he; linarith only [he,hd]
  have hr := radius_pos hd ht
  obtain ⟨v,hn,hv⟩ := eigen he.le
  by_cases ha : ang f v = 0
  swap
  · apply strong_orient (v:=v) hd
    simpa [hv] using mul_pos (sq_pos_of_ne_zero ha) hr
  have hu : turn f v ≠ 0 := fun hu => hi ⟨v,hn,ha,.inr hu⟩
  let w := perp v
  let L := fun t : ℝ => t^2 * rotation f p w ^2 * energy f p (v+t • w)
  let U := fun t : ℝ => (turn f v+t*dang f w v+t^2*ang f w)^2 * radius f p
  have h₁ : Continuous L := by unfold L energy metric act dot; fun_prop
  have h₂ : Continuous U := by unfold U; fun_prop
  have h₃ : L 0 < U 0 := by simpa [L,U] using mul_pos (sq_pos_of_ne_zero hu) hr
  have hu' := h₁.continuousAt.eventually_lt h₂.continuousAt h₃
  obtain ⟨t,hne,hlt⟩ := (eventually_mem_nhdsWithin.and
    (hu'.filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))).exists
  apply strong_orient (v:=v+t • w) hd
  rw [double_eigen he hv]
  have hi := angular f v t
  rw [ha,zero_add] at hi
  rw [hi]
  have ht := mul_lt_mul_of_pos_left hlt (sq_pos_of_pos (show 0 < t from hne))
  unfold U L w at *
  linarith only [ht]

end Chambers.Collar