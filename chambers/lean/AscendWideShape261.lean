import AscendFullStack261

/-! Compactification of profile coefficients with the angular
part fixed. It includes small indices in the mixed sector. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles One
variable {p : Params} {b : Positive.Profile}

theorem FullBox.beta (h : FullBox p b) : 0<p.β := by
  have he := h.correction_eq (-1)
  unfold Positive.correction at he
  have hs := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg b.u_pos (show -1-b.ρ<0 by linarith [b.ρ_pos]))
    (show 0< -1+b.S by linarith [h.one])
  exact pos_of_mul_neg_left (show p.β*(-1-p.A)<0 by linarith only [he,hs]) (by linarith [h.basic.1])

theorem FullBox.rho (h : FullBox p b) : b.ρ≤4+index p := by
  rcases h.either with hi|hl
  · linarith only [hi.rho,h.idx]
  linarith only [hl.2.2]

theorem FullBox.radius (h : FullBox p b) : p.A<2 := by
  rcases h.either with hi|hl
  · exact hi.radius.trans_lt hi.roof
  linarith only [hl.2.1,h.low_one]

theorem FullBox.last (h : FullBox p b) {E : ℝ} (he : E≤p.e) : b.S≤size p E+index p := by
  have hneg : 0 < -p.θ := h.toRepresents.u_eq ▸ b.u_pos
  have he' := congrArg (fun v : Base => v.2.1) (lift_eq h.hp h.toRepresents)
  change weight p*(1-p.A)-p.θ*(b.ρ-b.S)=p.e at he'
  have ha : |1-p.A|≤1 := abs_le.mpr ⟨by linarith [h.radius],by linarith [h.basic.1]⟩
  have hv : weight p*(1-p.A)≤|weight p| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ha
  have ht : b.S-b.ρ≤(|weight p|+|E|)/(-p.θ) :=
    (le_div_iff₀ hneg).mpr (by linarith only [he,he',hv,neg_abs_le E])
  unfold size
  linarith only [h.rho,ht]

def fullBody (p : Params) (E : ℝ) : Set Base :=
  {v | p.A≤v.1 ∧ v.1≤2 ∧ v.1≤v.2.1 ∧ (1+2*index p)^2≤v.2.2 ∧
    v.2.1≤4+index p ∧ v.2.2≤size p E+index p ∧
    if 1/3<p.q then v.1≤largeRadius p ∧ (4*v.2.1^2≤9*index p*v.1 ∨ v.2.1≤2*v.1)
      else v.1≤p.k/(1+p.q) ∧ v.2.1≤ index p}

theorem compact_fullBody (p : Params) (E : ℝ) : IsCompact (fullBody p E) := by
  have hc : IsClosed (fullBody p E) := by
    unfold fullBody
    split <;> simp only [Set.ofPred_and,Set.ofPred_or]
    all_goals repeat' first | apply IsClosed.inter | apply IsClosed.union | apply isClosed_le <;> fun_prop
  refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) :
    IsCompact (Icc p.A 2 ×ˢ (Icc p.A (4+index p) ×ˢ Icc 0 (size p E+index p)))).of_isClosed_subset hc ?_
  exact fun _ h => ⟨⟨h.1,h.2.1⟩,⟨h.1.trans h.2.2.1,h.2.2.2.2.1⟩,
    ⟨(sq_nonneg _).trans h.2.2.2.1,h.2.2.2.2.2.1⟩⟩

theorem FullBox.inside {v : Base} (h : FullBox (fit p v) b) {E : ℝ} (h₁ : p.A≤v.1) (h₂ : E≤v.2.1) :
    v∈lift p '' fullBody p E := by
  refine ⟨(v.1,b.ρ,b.S),⟨h₁,h.radius.le,h.left,h.cutoff,h.rho,h.last h₂,?_⟩,lift_eq h.hp h.toRepresents⟩
  rcases h.either with hi|hl
  · rw [ite_eq_left (show 1/3<p.q from hi.large)]
    exact ⟨hi.radius,hi.right⟩
  rw [ite_eq_right (show ¬1/3<p.q from hl.1.not_gt)]
  exact hl.2

theorem FullBox.decode {v : Base} (h : FullBox p b) {E : ℝ} (hv : v∈lift p '' fullBody p E) :
    ∃ a, FullBox (fit p v) a := by
  obtain ⟨s,⟨h₁,h₂,h₃,h₄,_,_,h₅⟩,rfl⟩ := hv
  have ha := h.basic.1.trans_le h₁
  have hr := ha.trans_le h₃
  have hs : 0<s.2.2 := by nlinarith [h.idx]
  let a : Positive.Profile := { b with A:=s.1,ρ:=s.2.1,S:=s.2.2,A_pos:=ha,ρ_pos:=hr,S_pos:=hs }
  have h' : Positive.Represents (fit p (lift p s)) a := by
    refine ⟨h.q,rfl,?_⟩
    intro y
    rw [factors h.hp s ha y,←h.toRepresents.u_eq]
    rfl
  refine ⟨a,h',h₃,h₄,?_⟩
  split at h₅
  · rename_i hi
    exact .inl ⟨h',hi,h₅.1,h₃,h₄,h₅.2⟩
  · rename_i hi
    exact .inr ⟨le_of_not_gt hi,h₅⟩

end Chambers.Ascend
