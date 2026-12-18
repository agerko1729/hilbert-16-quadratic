import SctBendFrame261

/-! The cubic motion moves the old saddle strictly
    between the tangent barriers. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Bend.Data
open Cut (Far)
variable {m : Data} {z : ℝ}

def Fit (m : Data) (z : ℝ) := m.Basic ∧ Far (m.sec z) m.r ∧ 0<m.amp ∧ m.η∈Ioo 0 1

theorem Fit.Aneg (h : m.Fit z) : m.A<0 :=
  (h.1.loaded z).2.2.1 ▸ h.2.1.scores.1
theorem Fit.Dneg (h : m.Fit z) : m.D<0 :=
  (h.1.loaded z).2.2.2.1 ▸ h.2.1.scores.2.2
theorem Fit.Vpos (h : m.Fit z) : 0<m.V := by
  have hv:=h.2.1.scores.2.1
  rw [(h.1.loaded z).2.2.2.2] at hv
  linarith only [hv]

def jump (m : Data) := m.dc-m.coeff*m.c

theorem Basic.jump_id (h : m.Basic) :
    m.jump*(m.A*(m.A+m.D)+m.V)= -m.c*(m.A+m.η*m.D)*m.amp := by
  unfold jump dc coeff dr da dd dv amp τ M
  rw [h.v,c]
  field_simp [(sub_pos.mpr h.2).ne',h.1.ne];ring

theorem Fit.jump_pos (h : m.Fit z) : 0<m.jump := by
  apply pos_of_mul_pos_left _ (add_pos (mul_pos_of_neg_of_neg h.Aneg h.1.1) h.Vpos).le
  rw [h.1.jump_id]
  exact mul_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos h.1.pos)
    (add_neg h.Aneg (mul_neg_of_pos_of_neg h.2.2.2.1 h.Dneg))) h.2.2.1

theorem Basic.peg (h : m.Basic) :
    (m.frame (1,0)).2= -m.c ∧ m.chord (m.frame (1,0))=0 ∧ m.Q (m.frame (1,0))=0 := by
  refine ⟨by simp [frame],?_,?_⟩
  · unfold frame chord L;linear_combination -h.value
  have he:=congrArg Prod.snd (h.drive 0 (1,0))
  rw [show vel (m.sec 0).W (1,0)=0 from (SecWeak.other ..).1] at he
  simpa [frame,W] using he.symm

theorem Basic.peg_ok (h : m.Basic) : m.denom (m.frame (1,0))≠0 := by
  rw [denom,h.peg.2.2,h.peg.1]
  simpa using (sq_pos_of_ne_zero h.pos.ne').ne'

theorem Basic.net (h : m.Basic) :
    m.jet 0 (m.frame (1,0))-m.turn (1,0)=(-m.A*m.jump,m.jump) := by
  have he : L (m.frame (1,0))= -m.A*m.c := by
    have hh:=h.peg.2.1;unfold chord at hh;rw [h.peg.1] at hh;linarith only [hh]
  unfold jet S denom
  rw [h.peg.2.2,h.peg.2.1,h.peg.1,he]
  ext <;> simp [turn,jump]
  · unfold dc da coeff
    linear_combination (m.dr+m.A*(3*m.A^2+2*m.A*m.D+m.M))*m.c*h.value
  field_simp [h.pos.ne'];ring

theorem Fit.vertical (h : m.Fit z) : Cut.vertical (m.sec z) (m.motion 0 (1,0)) := by
  let v:=m.motion 0 (1,0)
  have he : m.frame v=(-m.A*m.jump,m.jump) := (h.1.undo _).trans h.1.net
  have hv : 0<v.2 := by
    unfold v motion
    rw [h.1.net]
    change 0<(m.r*m.jump+(-m.A*m.jump))/(m.c*(1+m.r^2))
    exact div_pos (by linarith only [mul_pos (sub_pos.mpr h.1.2) h.jump_pos]) (mul_pos h.1.pos (by positivity))
  have hc:=h.2.1.chord v
  rw [h.1.cross,(h.1.loaded z).2.2.1,he] at hc
  obtain ⟨hl,hr⟩:=h.2.1.between
  change Cut.vertical (m.sec z) v
  refine ⟨hv,?_,?_⟩ <;> linarith only [hc,mul_lt_mul_of_pos_right hl hv,mul_lt_mul_of_pos_right hr hv]

end Chambers.Sct.Bend.Data