import AxisBridge261

/-! A quartic with fixed simple zeros joins the two oblique
types. The parameter is the coefficient of the shear. -/
open Set
noncomputable section
namespace Chambers.AxisThree
open Chambers.Affine Chart Wheel

def quart (t : ℝ) := rect (16/25+t) (-23/5) (-23/5) 2 t (-66/25) 1
def P : Data := ⟨25/116,231/2900,341/435,1331/8700,11/30⟩
def Q : Data := ⟨6/23,42/575,-18/23,88/575,-2/5⟩

theorem frameP : Pushes ((2,1),(-66/25,1)) (-23/5,0) (quart (-41/25)) (P.F (115/58)) := by
  refine ⟨by norm_num [determinant,wedge],?_⟩
  intro q; ext <;> simp [pairH,ext_apply,act,hom,quart,P,Data.F,rect] <;> ring

theorem frameQ : Pushes ((2,1),(-11/5,6/5)) (-21/5,-1/5) (quart (-1)) (Q.F (251/115)) := by
  refine ⟨by norm_num [determinant,wedge],?_⟩
  intro q; ext <;> simp [pairH,ext_apply,act,hom,quart,Q,Data.F,rect] <;> ring

theorem quart_form (t : ℝ) : Form (quart t) := by rw [quart,rect_form]; norm_num

theorem quart_zero {p : Plane} {t : ℝ} (hp : vel (quart t) p = 0) :
    p = pt 1 (-1) ∨ p = pt 1 1 ∨ p = pt 1 (11/10) ∨ p = pt 1 (6/5) := by
  have h := (quart_form t).1
  obtain ⟨hn,he⟩ := h.point hp one_ne_zero
  have hq := (h.root hn).mp (he ▸ hp)
  rw [quart,rect_q] at hq
  have hv : (p.1-(-1))*(p.1-1)*((p.1-11/10)*(p.1-6/5))=0 := by linear_combination hq/2
  simp only [mul_eq_zero,sub_eq_zero] at hv
  rcases hv with (hv|hv)|hv|hv <;> rw [hv] at he
  · exact .inl he
  · exact .inr (.inl he)
  · exact .inr (.inr (.inl he))
  exact .inr (.inr (.inr he))

theorem quart_mem (t : ℝ) (ht : t ≤ -1) : quart t ∈ U := by
  have hn : Nonfocal (quart t) := by
    intro p hp
    rcases quart_zero hp with rfl|rfl|rfl|rfl <;>
      norm_num [quart,rect_det,rect_tr,pt] <;> nlinarith only [ht,sq_nonneg (t+1)]
  refine hn.regular (quart_form t).infty.1 ?_
  intro p hp
  rcases quart_zero hp with rfl|rfl|rfl|rfl <;> norm_num [quart,rect_det,pt]

theorem third : JoinedIn U (B 1).chosen (C (-1)).chosen := by
  have hP : P.Good := by norm_num [P,Data.Good]
  have hQ : Q.Good := by norm_num [Q,Data.Good]
  have hp := P.node_join hP (d:=115/58) (by norm_num [P]) (by norm_num [P])
  have hq := Q.node_join hQ (d:=251/115) (by norm_num [Q]) (by norm_num [Q])
  have hc : Continuous quart := by apply continuous_pi; intro i; fin_cases i <;> simp [quart,rect] <;> fun_prop
  have hj := Twin.interval hc (show (-41/25:ℝ) ≤ -1 by norm_num) (fun t ht => quart_mem t ht.2)
  have h₁ := frameP.joined (by norm_num [determinant,wedge]) hj.source_mem
  have h₂ := frameQ.joined (by norm_num [determinant,wedge]) hj.target_mem
  have hk := ((h₁.trans hp).symm.trans hj).trans (h₂.trans hq)
  exact (Data.connect (bgood one_ne_zero) hP (by norm_num [Data.Match,B,P])).trans
    (hk.trans (Data.connect hQ (cgood (by norm_num)) (by norm_num [Data.Match,Q,C])))

theorem fourth : JoinedIn U (B (-1)).chosen (C 1).chosen := by
  simpa [B,C,flip] using turn third

end Chambers.AxisThree