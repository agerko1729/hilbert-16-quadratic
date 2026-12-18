import BinestUpper261
import DualNine261

/-! Exact count for the degree-zero, two-nest part of the
decomposition. The one-direction components are completely
distinguished by the sign of the transverse cubic test. -/
open Set Function
noncomputable section
namespace Chambers.Binest
open Chambers.Affine
variable {s : ℝ}

theorem leading {x : Fields s} {n : ℕ} (h : Hopf.row x=((n,2,1,1),2,1)) :
    leadingTag x = 0 := by
  have hu : profile x=(n,2,1,1) := congrArg Prod.fst h
  have hs : (Zeros.saddles x).ncard=2 := congrArg (fun r : Profile => r.2.1) hu
  have ha : (Zeros.sources x).ncard=1 := congrArg (fun r : Profile => r.2.2.1) hu
  have hb : (Zeros.sinks x).ncard=1 := congrArg (fun r : Profile => r.2.2.2) hu
  have hh := (Zeros.profile_index x.2.1).2
  omega

theorem one_witness (b : Bool) : ∃ x : Fields 1, leadingTag x=0 ∧ (0 < Dual.test x ↔ b=true) := by
  cases b
  · obtain ⟨x,hx,he⟩ := Dual.row4.witness (s:=1) (by norm_num [Dual.sign])
    exact ⟨x,leading hx,by rw [he];norm_num⟩
  obtain ⟨x,hx,he⟩ := Dual.row9.witness (s:=1) (by norm_num [Dual.sign])
  exact ⟨x,leading hx,by rw [he];norm_num⟩

theorem one {x y : Fields 1} (hx : leadingTag x=0) (hy : leadingTag y=0) :
    ConnectedComponents.mk x = ConnectedComponents.mk y ↔ (0<Dual.test x ↔ 0<Dual.test y) := by
  refine ⟨Dual.invariant,?_⟩
  intro h
  obtain ⟨z,hz,he⟩ := one_witness (decide (¬ 0 < Dual.test x))
  obtain ⟨w,t,hw⟩ := charted x.2 hx
  obtain ⟨u,r,hu⟩ := charted y.2 hy
  obtain ⟨v,s,hv⟩ := charted z.2 hz
  simp only [decide_eq_true_eq] at he
  have hf : ¬ (w.P<0 ↔ v.P<0) := by
    intro hh
    have h' := Dual.invariant (same_component (hw.join hv hh))
    tauto
  have hg : ¬ (u.P<0 ↔ v.P<0) := by
    intro hh
    have h' := Dual.invariant (same_component (hu.join hv hh))
    tauto
  exact same_component (hw.join hu (by tauto))

theorem count_one : Cardinal.mk (subset 1) = 2 := by
  choose x hx he using one_witness
  let F : Bool → subset 1 := fun b => ⟨ConnectedComponents.mk (x b),x b,hx b,rfl⟩
  have hd : Injective F := by
    intro i j h
    have hu := Dual.invariant (congrArg Subtype.val h)
    rw [he,he] at hu
    cases i <;> cases j <;> simp_all
  exact le_antisymm one_upper (by simpa using Cardinal.mk_le_of_injective hd)

theorem count_three : Cardinal.mk (subset (-1)) = 1 := by
  obtain ⟨x,hx⟩ := Dual.row8.gives (s:= -1) (by norm_num [Dual.sign])
  let u : subset (-1) := ⟨ConnectedComponents.mk x,x,leading hx,rfl⟩
  exact le_antisymm three_upper (Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr ⟨u⟩))

theorem exact_six : 2 * (Cardinal.mk (subset 1) + Cardinal.mk (subset (-1))) = 6 := by
  rw [count_one,count_three];norm_num
end Chambers.Binest
