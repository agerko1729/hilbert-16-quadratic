import AscendRoots261
import AscendBranch261

/-! The affine coefficients are polynomial functions of the damping
root and the two roots of the corrected force. A lower cutoff on the
linear y coefficient bounds all three profile coordinates. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles One
variable {p : Params} {b : Positive.Profile}

def weight (p : Params) := (1+p.q)*(1-2*p.q)/((1-p.q)*(1+2*p.q)^2)
def lift (p : Params) (v : Base) : Base :=
  (v.1,weight p*(1-v.1)-p.θ*(v.2.1-v.2.2),
      (1+p.q)*((1-v.1)^2+v.1/(1-p.q))/(1+2*p.q)^2-p.θ*v.2.1*v.2.2)
theorem lift_cont (p : Params) : Continuous (lift p) := by unfold lift;fun_prop
@[simp] theorem fit_lift (v : Base) : lift (fit p v)=lift p := rfl

theorem factors (hp : p.saddleRange) (v : Base) (hv : 0<v.1) (y : ℝ) :
    Positive.correction (fit p (lift p v)) y= -p.θ*(y-v.2.1)*(y+v.2.2) := by
  have hk : 1-p.q≠0 := hp.2.1
  have ht := hp.2.2.2
  dsimp [Positive.correction,fit,lift,weight,Params.α,Params.β,Params.θ,Params.k,
    Params.R,Params.xNull,Params.t]
  generalize he : 1+2*p.q=u at ht ⊢
  field_simp
  rw [←he]
  ring

theorem lift_eq (hp : p.saddleRange) (h : Positive.Represents p b) :
    lift p (p.A,b.ρ,b.S)=base p := by
  let v : Base := (p.A,b.ρ,b.S)
  let q := fit p (lift p v)
  have he (y : ℝ) : Positive.correction q y=Positive.correction p y := by
    rw [factors hp v hp.1 y,h.correction_eq,h.u_eq]
  have hh (y : ℝ) (hy : y≠0) : q.R y=p.R y := by
    rw [decomposition (p:=q) hp hy,decomposition hp hy,he]
    rfl
  have hu (y : ℝ) (hy : y≠0) : q.e*y + q.j=p.e*y+p.j := by
    have hs := hh y hy
    rw [q.R_expand hy,p.R_expand hy] at hs
    rw [show q.C=p.C from rfl,show q.t=p.t from rfl,show q.A=p.A from rfl,show q.q=p.q from rfl] at hs
    linarith only [hs]
  have h₁ := hu 1 one_ne_zero
  have h₂ := hu (-1) (by norm_num)
  exact Prod.ext rfl (Prod.ext (show q.e=p.e by linarith only [h₁,h₂])
    (show q.j=p.j by linarith only [h₁,h₂]))

theorem Box.rho (h : Box p b) : b.ρ≤4 := by
  have ha := h.radius.trans_lt h.roof
  rcases h.right with hr|hr
  · have ht := mul_le_mul h.idx.2.le ha.le h.basic.1.le (show (0:ℝ)≤2 by norm_num)
    nlinarith only [hr,ht]
  linarith only [ha,hr]

def size (p : Params) (E : ℝ) := 4+(|weight p|+|E|)/(-p.θ)
theorem Box.last (h : Box p b) {E : ℝ} (he : E≤p.e) : b.S≤size p E := by
  have hneg : 0 < -p.θ := h.toRepresents.u_eq ▸ b.u_pos
  have he' := congrArg (fun v : Base => v.2.1) (lift_eq h.hp h.toRepresents)
  change weight p*(1-p.A)-p.θ*(b.ρ-b.S)=p.e at he'
  have ha : |1-p.A|≤1 := abs_le.mpr ⟨by linarith [h.radius,h.roof],by linarith [h.basic.1]⟩
  have hv : weight p*(1-p.A)≤|weight p| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ha
  have ht : b.S-b.ρ≤(|weight p|+|E|)/(-p.θ) :=
    (le_div_iff₀ hneg).mpr (by linarith only [he,he',hv,neg_abs_le E])
  unfold size
  linarith only [h.rho,ht]

def body (p : Params) (E : ℝ) : Set Base :=
  {v | p.A≤v.1 ∧ v.1≤largeRadius p ∧ v.1≤v.2.1 ∧ (1+2*index p)^2≤v.2.2 ∧
    v.2.1≤4 ∧ v.2.2≤size p E ∧ (4*v.2.1^2≤9*index p*v.1 ∨ v.2.1≤2*v.1)}

theorem compact_body (p : Params) (E : ℝ) : IsCompact (body p E) := by
  have hc : IsClosed (body p E) := by
    unfold body
    simp only [Set.ofPred_and,Set.ofPred_or]
    repeat' first | apply IsClosed.inter | apply IsClosed.union | apply isClosed_le <;> fun_prop
  refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) :
    IsCompact (Icc p.A (largeRadius p) ×ˢ (Icc p.A 4 ×ˢ Icc 0 (size p E)))).of_isClosed_subset hc ?_
  exact fun _ h => ⟨⟨h.1,h.2.1⟩,⟨h.1.trans h.2.2.1,h.2.2.2.2.1⟩,
    ⟨(sq_nonneg _).trans h.2.2.2.1,h.2.2.2.2.2.1⟩⟩

theorem Box.inside {v : Base} (h : Box (fit p v) b) {E : ℝ} (h₁ : p.A≤v.1) (h₂ : E≤v.2.1) :
    v∈lift p '' body p E :=
  ⟨(v.1,b.ρ,b.S),⟨h₁,h.radius,h.left,h.cutoff,h.rho,h.last h₂,h.right⟩,lift_eq h.hp h.toRepresents⟩

theorem Box.decode {v : Base} (h : Box p b) {E : ℝ} (hv : v∈lift p '' body p E) :
    ∃ a, Box (fit p v) a := by
  obtain ⟨s,⟨h₁,h₂,h₃,h₄,_,_,h₅⟩,rfl⟩ := hv
  have ha := h.basic.1.trans_le h₁
  have hr := ha.trans_le h₃
  have hs : 0<s.2.2 := by nlinarith [h.idx.1]
  let a : Positive.Profile := { b with A:=s.1,ρ:=s.2.1,S:=s.2.2,A_pos:=ha,ρ_pos:=hr,S_pos:=hs }
  refine ⟨a,⟨h.q,rfl,?_⟩,h.large,h₂,h₃,h₄,h₅⟩
  intro y
  rw [factors h.hp s ha y,←h.toRepresents.u_eq]
  rfl

end Chambers.Ascend
