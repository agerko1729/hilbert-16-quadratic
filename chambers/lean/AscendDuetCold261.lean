import AscendDuetDrift261
import AscendDuetScale261

/-! One match at a strong sink suffices for uniqueness of the
    upper equilibrium and strict attraction of every opposite return. -/
open Set
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles Saddle Confinement Restoration One.Stable
open Fence.Port (Pair)
open Bautin (model)
variable {p : Params} {m : Plane} {n : ℕ∞ × ℕ∞} {b : Positive.Profile}

structure Cold (p : Params) (b : Positive.Profile) : Prop extends LargerSide p where
  repr : Positive.Represents p b
  shift : b.d≤0
  high : 1<b.S

theorem Data.asCold (h : Data n p m) (ht : p.field.trace m<0) (hb : Positive.Represents p b) :
    Cold p b := by
  have hd := h.cold hb ht
  obtain ⟨G,hG⟩ := h.mark
  obtain ⟨v⟩ := (regular_nest h.toLargerSide.hp h.high).flight G hG
  obtain ⟨hi,hj,hk,_⟩ := One.sink_occupation hb hd v
  have hv : 1<b.cutoff := by
    unfold Positive.Profile.cutoff
    linarith only [div_pos (show 0<b.k from sub_pos.mpr b.q_lt) b.q_pos]
  exact ⟨h.toLargerSide,hb,hd.le,lt_trans (by nlinarith only [hv]) (hi.trans (hj.trans hk))⟩

variable (h : Cold p b)
include h
theorem Cold.low : b.ρ≤p.A := h.repr.A ▸ sub_nonpos.mp h.shift
theorem Cold.secondary : 0<p.R (-1) := by
  rw [(Fence.Two.levels h.repr).2]
  exact mul_pos (mul_pos b.u_pos (add_pos b.ρ_pos zero_lt_one)) (sub_pos.mpr h.high)

theorem Cold.straight (hd : b.d<0) : StraightRise p (Fence.Port.lift p) := by
  open Fence.Port in
  have hr : p.R p.A<0 := by
    rw [(Fence.Two.levels h.repr).1]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg b.u_pos hd) (add_pos h.pos b.S_pos)
  have hα : 0<p.α := div_pos (neg_pos.mpr hr) (add_pos zero_lt_one h.pos)
  have hβ : 0<p.β := div_pos h.secondary (add_pos zero_lt_one h.pos)
  refine ⟨h.toLargerSide.hp,h.left,sub_pos.mpr h.right,fun y _ => (eval_lift p y).symm ▸ neg_pos.mpr hr,rfl,?_,
    neg_pos.mpr hr,h.theta,hα,hβ,?_,?_⟩
  · rw [h.repr.correction_eq,zero_sub,zero_add]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg b.u_pos (neg_neg_of_pos b.ρ_pos)) b.S_pos
  · simp [Fence.Port.lift,Drive.eval,hr.le]
  rw [Drive.shifted_α,eval_lift]
  simp [Params.α]

theorem Cold.upper (hd : b.d<0) (hm : m∈p.field.marks) (hy : 0<m.2) : Well p m := by
  have he := (disk_marks _).subset_good hm
  obtain ⟨G,hG⟩ := hm
  obtain ⟨v⟩ := (regular_nest h.toLargerSide.hp hy).flight G hG
  have hc := Conditions.of_match h.repr hd v
  refine ⟨h.toLargerSide,hy,he.1,good_det he,?_⟩
  intro a ha h₀
  exact (h.straight hd).marks_equal h.repr v hc (left_mem_Icc.mpr zero_le_one) ha.le hy.le
    (by rw [Drive.zero];exact h₀) (by rw [Drive.zero];exact he.1)

theorem Cold.strict {G : Orbit} {P : ℝ → ℝ} {r : ℝ}
    (hΓ : G⊆upperHalfPlane) (hP : ReturnAt p.flipped.field G P r) : deriv P r<1 := by
  have hd : 0<b.flip.d := by rw [b.flip_d];exact div_pos (sub_pos.mpr h.high) b.A_pos
  by_contra! hn
  have hc := (ChamberInputs.positive_source_domain h.toLargerSide.mirror.hp h.repr.flip hd hΓ hP hn).2.1
  apply hc
  apply b.flip.criterion_of_le
  rw [b.flip_s]
  exact (div_nonpos_of_nonpos_of_nonneg h.shift b.A_pos.le).trans hd.le

theorem Cold.back_descends (hm : m∈p.flipped.field.marks) (hy : 0<m.2) :
    Descends p.flipped m := by
  obtain ⟨G,hG⟩ := hm
  obtain ⟨x,hx⟩ := crossed hG.2.1 hy hG.1.1 hG.2.2
  refine ⟨x,hx,?_⟩
  intro y _ he
  by_contra! hn
  obtain ⟨G,P,r,hg,_,hr,hd⟩ := middle he hn
  exact (h.strict hg hr).not_ge hd

end Chambers.Ascend.Duets
