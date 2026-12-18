import AxisRise261
import HyperPath261

/-! Connected nodal strata of an aligned triple. Below unit
leading coefficient use the excess over the discriminant
threshold as a coordinate. -/
open Set
noncomputable section
namespace Chambers.AxisThree.Data
open Chambers.Affine Chart Wheel
open Duet.Hyper.Data (mix same_sign)
variable {z w : Data} {t : ℝ}

def excess (z : Data) := z.b^2-4*(1-z.k)*z.c
def chosen (z : Data) := z.F z.high
def Match (z w : Data) := 0 < z.s*w.s ∧
  ((1 < z.k ∧ 1 < w.k) ∨ (z.k < 1 ∧ w.k < 1 ∧ 0 < z.b*w.b))

def interp (z w : Data) (t : ℝ) : Data :=
  let k := mix z.k w.k t
  let c := mix z.c w.c t
  let b := if 1 < z.k then mix z.b w.b t else
    (if 0 < z.b then 1 else -1)*Real.sqrt (4*(1-k)*c + mix z.excess w.excess t)
  ⟨k,mix z.a w.a t,b,c,mix z.s w.s t⟩

theorem endpoints (h : Match z w) : interp z w 0 = z ∧ interp z w 1 = w := by
  rcases h.2 with h|h
  · simp [interp,h.1,mix]
  rcases mul_pos_iff.mp h.2.2 with hs|hs
  · simp [interp,h.1.not_gt,hs.1,mix,excess,Real.sqrt_sq_eq_abs,abs_of_pos hs.1,abs_of_pos hs.2]
  simp [interp,h.1.not_gt,hs.1.not_gt,mix,excess,Real.sqrt_sq_eq_abs,abs_of_neg hs.1,abs_of_neg hs.2]

theorem interp_good (hz : z.Good) (hw : w.Good) (h : Match z w) (ht : t ∈ Icc 0 1) :
    (interp z w t).Good := by
  let v := interp z w t
  have hk : 0 < v.k := Duet.mix_pos hz.1 hw.1 ht
  have ha : 0 < v.a := Duet.mix_pos hz.2.1 hw.2.1 ht
  have hac : v.a < v.c := by
    change mix z.a w.a t < mix z.c w.c t
    unfold mix
    linarith only [Duet.mix_pos (sub_pos.mpr hz.2.2.1) (sub_pos.mpr hw.2.2.1) ht]
  have hc := ha.trans hac
  refine ⟨hk,ha,hac,right_ne_zero_of_mul (same_sign h.1 ht).ne',?_⟩
  change v.k ≠ 1 ∧ 4*(1-v.k)*v.c < v.b^2
  rcases h.2 with h|h
  · have hh : 1 < v.k := by
      change 1 < mix z.k w.k t
      unfold mix; linarith only [Duet.mix_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2) ht]
    exact ⟨hh.ne',(mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr hh)) hc).trans_le
      (sq_nonneg _)⟩
  have hh : v.k < 1 := by
    change mix z.k w.k t < 1
    unfold mix; linarith only [Duet.mix_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2.1) ht]
  have he : 0 < mix z.excess w.excess t := Duet.mix_pos (sub_pos.mpr hz.2.2.2.2.2)
    (sub_pos.mpr hw.2.2.2.2.2) ht
  let X := 4*(1-v.k)*v.c+mix z.excess w.excess t
  have hx : 0 ≤ X := (add_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hh)) hc) he).le
  have hX : v.b^2 = X := by
    have he' : v.b = (if 0 < z.b then 1 else -1)*Real.sqrt X := by
      exact ite_eq_right h.1.not_gt
    rw [he',mul_pow,Real.sq_sqrt hx]
    split <;> norm_num
  exact ⟨hh.ne,hX.symm ▸ lt_add_of_pos_right _ he⟩

theorem continuous_interp (z w : Data) (t : ℝ) (ht : (interp z w t).Good) :
    ContinuousAt (fun t => (interp z w t).chosen) t := by
  have hk : ContinuousAt (fun t => (interp z w t).k) t := by dsimp only [interp,mix]; fun_prop
  have ha : ContinuousAt (fun t => (interp z w t).a) t := by dsimp only [interp,mix]; fun_prop
  have hb : ContinuousAt (fun t => (interp z w t).b) t := by
    dsimp only [interp,mix]
    split <;> fun_prop
  have hc : ContinuousAt (fun t => (interp z w t).c) t := by dsimp only [interp,mix]; fun_prop
  have hs : ContinuousAt (fun t => (interp z w t).s) t := by dsimp only [interp,mix]; fun_prop
  have hn := ht.2.2.2.1
  apply continuousAt_pi.mpr; intro i
  fin_cases i <;> simp [chosen,F,Chart.rect,high] <;> fun_prop (disch := positivity)

theorem connect (hz : z.Good) (hw : w.Good) (h : Match z w) : JoinedIn U z.chosen w.chosen := by
  obtain ⟨h₀,h₁⟩ := endpoints h
  have hc : ContinuousOn (fun t => (interp z w t).chosen) (Icc 0 1) :=
    fun t ht => (continuous_interp z w t (interp_good hz hw h ht)).continuousWithinAt
  apply JoinedIn.ofLine hc (by simp [h₀]) (by simp [h₁])
  rintro _ ⟨t,ht,rfl⟩
  exact (interp z w t).nodal (interp_good hz hw h ht) le_rfl

theorem node_join (z : Data) (h : z.Good) {d : ℝ}
    (ht : 0 < d+z.b) (hd : 4*(z.c-z.a) ≤ (d+z.b)^2) : JoinedIn U (z.F d) z.chosen := by
  have hn : Nonfocal (z.F d) := by
    intro p hp
    rcases z.cover h hp with hy|rfl|rfl
    · exact (z.axis h hp hy).2
    · rw [(z.top h d).2.1,(z.top h d).2.2]; exact hd
    linarith only [(z.corner h d).2,sq_nonneg (tr (z.F d) z.side)]
  have hi := (z.infty h d).1
  have hf := hn.regular hi (fun p hp hd => z.finite h ht ⟨p,hp,.inl hd⟩)
  exact z.ascend h ht hf (fun _ _ => (hn.clear hi (simple_of_mem hf)).no_orbit)

end Chambers.AxisThree.Data