import SkiesHub261

/-! When the unused extreme has the wrong trace sign for a
return, moving along the occupied trace wall is circuit free. -/
open Set Function
noncomputable section
namespace Chambers.Trine.Data
open Chambers.Affine Wheel Skies
variable {w u : Data}
def westZero (w : Data) (x : ℝ) := {w with v:=x,d:=0}
def eastZero (w : Data) (x : ℝ) := {w with A:=x,d:=({w with A:=x} : Data).bal}
theorem eastZero_rate (w : Data) (x : ℝ) : (w.eastZero x).U₂ (w.eastZero x).v=0 := by
  rw [balance];exact sub_self _

namespace Roots
variable (h : w.Roots) {t : ℝ}
include h

theorem east_only (hl : 0≤w.d) (hr : w.Right) : w.target∈TraceWall.locus 1 1 := by
  obtain ⟨hs,ht⟩ := h.right_needs hr
  have hp := h.after_gate hs.le
  exact h.wall hp (h.no_circuit hp (fun hv _=>(hv.not_ge hl).elim) (fun _ _=>hr)) one_ne_zero one_ne_zero
    (by simpa using hl) (by simpa using ht)

theorem west_only (hl : w.Left) (hr : w.U₂ w.v≤0) : w.target∈TraceWall.locus (-1) (-1) := by
  obtain ⟨hs,ht⟩ := h.left_needs hl
  have hp := h.after_gate hs.le
  exact h.wall hp (h.no_circuit hp (fun _ _=>hl) (fun hv _=>(hv.not_ge hr).elim)) (by norm_num) (by norm_num)
    (by simpa using ht) (by simpa using hr)

theorem outEast (ht : w.A≤t) : (w.eastZero t).Roots := ⟨h.k,h.hA.trans_le ht,h.hB,h.hC,h.v⟩
theorem outWest (ht : w.v≤t) : (w.westZero t).Roots := ⟨h.k,h.hA,h.hB,h.hC,h.v.trans_le ht⟩

theorem easy_east (hl : 0≤w.d) (hr : w.Right) :
    ∃u : Data,u.Tie ∧ JoinedIn (TraceWall.locus 1 1) w.target u.target := by
  have ht := (h.right_needs hr).2
  have hj := h.skew_arc ht (fun x hx=>(h.turn x).east_only (add_nonneg hl hx.1) (h.skew_right hr hx.1 hx.2))
  have hj' : w.skew (w.U₂ w.v)=w.eastZero w.A := by
    change {w with d:=w.d+w.U₂ w.v}={w with d:=w.bal}
    rw [w.balance,show w.d+(w.bal-w.d)=w.bal by ring]
  rw [hj'] at hj
  let v := w.v+w.shiftBal
  have hv : w.A≤v := by
    rw [w.balance,h.factBal] at ht
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (hl.trans (sub_nonneg.mp ht)) h.posBal)
  have he (t : ℝ) (ht : w.A≤t) :
      (w.eastZero t).bal = (t+w.v)*(w.k+1)*(v-t) := (h.outEast ht).factBal
  have hb : (w.eastZero v).bal=0 := by rw [he v hv,sub_self,mul_zero]
  refine ⟨w.eastZero v,⟨h.outEast hv,hb,hb⟩,hj.trans ?_⟩
  refine arc hv (fun t _=>?_) (fun t ht=>h.outEast ht.1) ?_
  · constructor <;> unfold eastZero bal <;> fun_prop
  intro t ht
  have g := h.outEast ht.1
  apply g.east_only _ (g.weak_east (w.eastZero_rate t))
  change 0≤(w.eastZero t).bal
  rw [he t ht.1]
  exact mul_nonneg g.posBal.le (sub_nonneg.mpr ht.2)

theorem easy_west (hl : w.Left) (hr : w.U₂ w.v≤0) :
    ∃u : Data,u.Tie ∧ JoinedIn (TraceWall.locus (-1) (-1)) w.target u.target := by
  have ht := (h.left_needs hl).2
  have hj : JoinedIn (TraceWall.locus (-1) (-1)) w.target (w.skew (-w.d)).target := by
    apply h.skew_arc (neg_nonneg.mpr ht)
    intro x hx
    apply (h.turn x).west_only (h.skew_left hl hx.1 (by linarith only [hx.2]))
    change (w.skew x).U₂ w.v≤0
    rw [skew_rate];exact sub_nonpos.mpr (hr.trans hx.1)
  rw [show w.skew (-w.d)=w.westZero w.v by simp [skew,westZero]] at hj
  let v := w.A-w.shiftBal
  have hv : w.v≤v := by
    rw [w.balance,h.factBal] at hr
    unfold v;linarith only [nonpos_of_mul_nonpos_right ((sub_nonpos.mp hr).trans ht) h.posBal]
  have he (t : ℝ) (ht : w.v≤t) :
      (w.westZero t).bal = (w.A+t)*(w.k+1)*(t-v) := by
    rw [(h.outWest ht).factBal];unfold v westZero shiftBal;ring
  have hb : (w.westZero v).bal=0 := by rw [he v hv,sub_self,mul_zero]
  refine ⟨w.westZero v,⟨h.outWest hv,rfl,hb⟩,hj.trans ?_⟩
  refine arc hv (fun t _=>?_) (fun t ht=>h.outWest ht.1) ?_
  · constructor <;> unfold westZero <;> fun_prop
  intro t ht
  have g := h.outWest ht.1
  apply g.west_only (g.weak_west rfl)
  rw [balance,he t ht.1,show (w.westZero t).d=0 from rfl,sub_zero]
  exact mul_nonpos_of_nonneg_of_nonpos g.posBal.le (sub_nonpos.mpr ht.2)

theorem east_join (g : u.Roots) (hl : 0≤w.d) (hr : w.Right) (gl : 0≤u.d) (gr : u.Right)
    (hw : w.f∈U) (hu : u.f∈U) : JoinedIn U w.f u.f := by
  obtain ⟨x,hx,hx'⟩ := h.easy_east hl hr
  obtain ⟨y,hy,hy'⟩ := g.easy_east gl gr
  exact TraceWall.joins (hx'.trans ((hx.join hy one_ne_zero one_ne_zero).trans hy'.symm)) hw hu

theorem west_join (g : u.Roots) (hl : w.Left) (hr : w.U₂ w.v≤0) (gl : u.Left) (gr : u.U₂ u.v≤0)
    (hw : w.f∈U) (hu : u.f∈U) : JoinedIn U w.f u.f := by
  obtain ⟨x,hx,hx'⟩ := h.easy_west hl hr
  obtain ⟨y,hy,hy'⟩ := g.easy_west gl gr
  exact TraceWall.joins (hx'.trans ((hx.join hy (by norm_num) (by norm_num)).trans hy'.symm)) hw hu

end Roots
end Chambers.Trine.Data