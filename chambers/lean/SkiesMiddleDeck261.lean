import SkiesMiddleBands261

/-! Euclidean coordinates with interval fibers for two open
parts of the weak sheet. -/
open Set Function
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Chart Wheel Trine

def cut (k C v B A : ℝ) : Data :=
  ⟨k,C+A,C+B,C,v,-A*((2*k+1)*C+((k+1)*(C+A)+k*(v-(C+B)-C)))⟩
@[simp] theorem cut_a (k C v B A : ℝ) : a (cut k C v B A)=A := by simp [cut,a]
@[simp] theorem cut_b (k C v B A : ℝ) : b (cut k C v B A)=B := by simp [cut,b]
theorem cut_weak {k C v B A : ℝ} (h : (cut k C v B A).Roots) : Weak (cut k C v B A) := by
  apply (mul_eq_zero.mp ?_).resolve_left h.hC.ne'
  rw [h.tq];unfold Data.U₁ Data.N cut;ring
theorem weak_id {w : Data} (h : w.Roots) (ht : Weak w) :
    cut w.k w.C w.v (b w) (a w)=w := by
  have he := h.tq
  rw [ht,mul_zero] at he
  rcases w with ⟨k,A,B,C,v,d⟩
  simp [cut,a,b,Data.U₁,Data.N] at he ⊢
  linarith only [he]

namespace Deck
abbrev Point := Fin 4 → ℝ
def Domain (x : Point) := ∀ i,0<x i
def bit : Bool→ℝ | true=>1 | false=>0
def sign : Bool→ℝ | true=> -1 | false=>1
def Fit : Bool→Data→Prop | true=>High | false=>Low
def left (e : Bool) (x : Point) := 1/(x 3+x 0/x 1+bit e/(x 1+x 2))
def atRoot (e : Bool) (x : Point) (r : ℝ) := cut (1+x 0) (x 1) (x 2) (left e x) r
def encode (e : Bool) (w : Data) : Point := ![w.k-1,w.C,w.v,1/b w-(w.k-1)/w.C-bit e/u w]
def crest (e : Bool) (x : Point) := if e then
    left e x+(x 1+x 2)+(left e x+2*x 1)/(1+x 0)+(2*(1+x 0)+1)/(x 3*(1+x 0))
  else left e x+x 1
variable {x y : Point} {e : Bool} {w z : Data} {r s t : ℝ}

theorem domain (h : Sheet w) (he : Fit e w) : Domain (encode e w) := by
  intro i;fin_cases i
  · exact sub_pos.mpr h.h.k
  · exact h.h.hC
  · exact h.h.v
  cases e
  · simpa [encode,bit] using sub_pos.mpr ((gapJ h.h).mp h.hs)
  exact (higher h.h h.hs he.le).2

theorem left_id (e : Bool) (w : Data) : left e (encode e w)=b w := by
  unfold left encode
  change 1/(1/b w-(w.k-1)/w.C-bit e/u w+(w.k-1)/w.C+bit e/u w)=b w
  rw [show 1/b w-(w.k-1)/w.C-bit e/u w+(w.k-1)/w.C+bit e/u w=1/b w by ring]
  simp
theorem encoded (e : Bool) (h : Sheet w) : atRoot e (encode e w) (a w)=w := by
  rw [atRoot,left_id];simpa [encode] using weak_id h.h h.ht
@[simp] theorem a_val : a (atRoot e x r)=r := cut_a _ _ _ _ _
@[simp] theorem b_val : b (atRoot e x r)=left e x := cut_b _ _ _ _ _
theorem common (e : Bool) (x : Point) (r s : ℝ) : Common (atRoot e x r) (atRoot e x s) := ⟨rfl,rfl,rfl,rfl⟩
theorem identity : 1/b (atRoot e x r)-((atRoot e x r).k-1)/(atRoot e x r).C=x 3+bit e/(x 1+x 2) := by
  rw [b_val]
  change 1/(1/(x 3+x 0/x 1+bit e/(x 1+x 2)))-(1+x 0-1)/x 1=_
  simp only [one_div,inv_inv];ring
theorem J_val : J (atRoot true x r)=x 3 := by rw [J,identity];simp [bit,u,atRoot,cut]
theorem Domain.bound (h : Domain x) : 0<x 3+x 0/x 1+bit e/(x 1+x 2) := by
  have ha := h 0;have hb := h 1;have hc := h 2;have hd := h 3
  cases e <;> unfold bit <;> positivity
theorem Domain.sheet (h : Domain x) (hr : left e x<r) : Sheet (atRoot e x r) := by
  have hv : 0<left e x := one_div_pos.mpr h.bound
  have ha : (atRoot e x r).Roots :=
    ⟨lt_add_of_pos_right 1 (h 0),add_lt_add_right hr (x 1),lt_add_of_pos_right _ hv,h 1,h 2⟩
  refine ⟨ha,cut_weak ha,(gapJ ha).mpr (sub_pos.mp ?_)⟩
  rw [identity]
  exact add_pos_of_pos_of_nonneg (h 3) (div_nonneg (by cases e <;> simp [bit]) (add_pos (h 1) (h 2)).le)
theorem Domain.stands (h : Domain x) : left e x<crest e x := by
  cases e
  · exact lt_add_of_pos_right _ (h 1)
  have ha := h 0;have hb := h 1;have hc := h 2;have hd := h 3
  have hv : 0<left true x := one_div_pos.mpr h.bound
  unfold crest;dsimp
  exact ((lt_add_of_pos_right _ (add_pos hb hc)).trans (lt_add_of_pos_right _ (by positivity))).trans
    (lt_add_of_pos_right _ (by positivity))
theorem Domain.fit (h : Domain x) : Fit e (atRoot e x (crest e x)) := by
  have hs := (h.sheet (h.stands (e:=e))).h
  cases e
  · left
    rw [a_val,lip,b_val]
    change left false x+x 1<left false x+(x 1+x 2)+(left false x+2*x 1)/(1+x 0)
    have hr : 0<left false x := one_div_pos.mpr h.bound
    have ha := h 0;have hb := h 1
    linarith only [h 2,show 0<(left false x+2*x 1)/(1+x 0) by positivity]
  apply summit_high hs (by rw [J_val];exact h 3)
  rw [summit,J_val,a_val,lip,b_val];exact le_rfl
end Deck
end Chambers.Skies.Median