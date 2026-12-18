import FoldPack261
import FoldChord261
import HighPassage261

/-! The degenerate field is used only for the algebraic
location of the data in an open corridor. -/
open Set
noncomputable section
namespace Chambers.Twin.Pair.Frame
open Chambers.Affine Wheel
open Chart.Pair (Data)
variable {a : Chambers.Twin.Pair} {M : Matrix2} {i e : ℝ}
    (h : a.Frame M) (hi : i^2 = 1) (ho : 0 < M.1.1*i)
include h hi ho

theorem normalize_data (he : a.dest M e 6 ≠ 0) :
    ∃ N u, Pushes N u (a.form e) (a.data M i e).F ∧
      act N (-i,0)+u = (a.data M i e).L ∧ act N (i,0)+u = (a.data M i e).R := by
  obtain ⟨_,_,_,_,hm,hl,hr⟩ := h.collect hi ho he
  let Y := inv (a.basis M e)
  have ht := (h.push e).comp hm.inverse
  have hk (p q : Plane) (hv : act (a.basis M e) q+0 = a.img M e p) :
      act (compose Y M) p+(act Y (a.frameOffset M e) + -act Y 0) = q := by
    rw [act_zero,neg_zero,add_zero,act_comp,←act_add]
    change act Y (a.img M e p) = _
    rw [←hv,add_zero];exact inv_act _ _ hm.nonsingular
  exact ⟨_,_,ht,hk _ _ hl,hk _ _ hr⟩

theorem landing (hg : a.Good) (hw : a.Without e) (hs : |a.β| < e) (he : a.dest M a.fold 6 ≠ 0) :
    let b := a.data M i a.fold
    0 < b.A ∧ 0 < b.B ∧ b.Passage := by
  let b := a.data M i a.fold
  obtain ⟨ht,_,_,hc,_⟩ := h.collect hi ho he
  obtain ⟨N,u,hm,hl,hr⟩ := h.normalize_data hi ho he
  have hk : 1 < b.k := h.k _ _
  have hx := a.negative_cross hg hw
  have hy : 0 < a.tip.2 := a.reach_pos hg hx
  obtain ⟨ha,hb⟩ := a.collision hg hx
  let q := act N a.tip+u
  have hq : q ∈ zeros b.F := (frame_zeros hm _).mpr ha
  have hd : det b.F q = 0 := (hm.eigenvalues _).2.trans hb
  obtain ⟨hn,hp⟩ := b.rectangular.point hq (by rw [Data.id6];norm_num)
  have hP := (b.rectangular.root hn).mp (hp ▸ hq)
  have hD := b.rectangular.determinant hn hP
  rw [←hp,hd,mul_zero] at hD
  have h₁ : det b.F b.L ≠ 0 := by
    rw [←hl,(hm.eigenvalues _).2];exact (a.regular_axis hg (by simpa using hi)).ne'
  have h₂ : det b.F b.R ≠ 0 := by
    rw [←hr,(hm.eigenvalues _).2];exact (a.regular_axis hg hi).ne'
  have h₃ : q.1 ≠ -b.A := by
    intro hh;rw [hh] at hp
    exact h₁ (show det b.F (Chart.pt (b.F 6) (-b.A)) = 0 from hp ▸ hd)
  have h₄ : q.1 ≠ b.B := by
    intro hh;rw [hh] at hp
    exact h₂ (show det b.F (Chart.pt (b.F 6) b.B) = 0 from hp ▸ hd)
  obtain ⟨hW,hh⟩ := b.crash hk h₃ h₄ hP hD.symm
  obtain ⟨hA,hB⟩ := b.zero_height hk hc hh ht
  obtain ⟨h₅,h₆⟩ := h.surplus hi ho he (hs.trans (a.less_fold hg hw)) hA hB
  have hz : vel (a.form a.fold) 0 = (0,-a.v) := by simp [a.motion]
  have hj : b.chord q < 0 := b.behind hm (right_ne_zero_of_mul ho.ne') hl hr hz hg.2.1 hy hk hA hB h₅ hh.ge
  rw [hp,Data.id6] at hj
  refine ⟨hA,hB,?_⟩
  rcases b.which hB hn hj with h'|h'
  · exact .inl (b.narrow_flat hk hA hB hh (hW.trans_lt h'))
  exact .inr (b.corridor_flat hk hA hB hh h₅ h₆ (h'.trans_eq hW.symm))

end Chambers.Twin.Pair.Frame
