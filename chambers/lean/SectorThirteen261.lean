import StressExterior261
import DuplexMeet261
import AscendOne261
import Sum209261
/-! The one-nest count in the one-direction family
reduces to two four-equilibrium profiles of degree zero. -/
open Set
noncomputable section
namespace Chambers.OneOrbit.Plus
open Chambers.Affine
open SecWeak (Row)
variable {x : Row} {s : ℝ}

theorem options (x : sourceFields s equalCounts) :
    sizes x 0=(1,1) ∨ sizes x 0=(2,2) ∨ sizes x 0=(3,3) := by
  have hp : 1≤(sizes x 0).2 := one_le_encard_iff_nonempty.mpr x.2.2.2.2.2.1
  have hmax : (sizes x 0).2≤3 := (mark_bounds x).2 0
  obtain ⟨i,hi⟩:=ENat.ne_top_iff_exists.mp ((lt_of_le_of_lt hmax (by norm_num : (3:ℕ∞)<4)).ne_top)
  have he := x.2.2.2.2.2.2
  change (sizes x 0).1=(sizes x 0).2 at he
  rw [←hi] at he hp hmax
  have hi' : 1≤ i := by exact_mod_cast hp
  have hi'' : i≤3 := by exact_mod_cast hmax
  rcases (show i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl
  · exact .inl (Prod.ext he hi.symm)
  · exact .inr (.inl (Prod.ext he hi.symm))
  exact .inr (.inr (Prod.ext he hi.symm))
theorem layers (s : ℝ) : countOne s≤bins s equalCounts (1,1)+bins s equalCounts (2,2)+bins s equalCounts (3,3) := by
  let T:=layer s equalCounts
  have hc : T (1,1) ∪ T (2,2) ∪ T (3,3)=univ := by
    apply eq_univ_of_forall
    intro c
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
    have hh (n) (h : sizes x 0=n) : ConnectedComponents.mk x∈T n := ⟨x,rfl,h⟩
    rcases options x with h|h|h
    · exact .inl (.inl (hh _ h))
    · exact .inl (.inr (hh _ h))
    exact .inr (hh _ h)
  rw [countOne,←Cardinal.mk_univ,←hc]
  apply (Cardinal.mk_union_le _ _).trans
  apply add_le_add_left
  exact Cardinal.mk_union_le _ _

def Opposite := ∀x y:Row,profile x=(1,2,1,1) → profile y=(1,2,1,1) →
  sizes x 0=(1,1) → sizes y 0=(1,1) → ConnectedComponents.mk x=ConnectedComponents.mk y
def Equal := Twin.Branch.all⊆Twin.Branch.covered
def classic (i : Fin 5) : Row := (realized0 (Fin.castLE (by decide) i)).choose
def branches (b : Bool) : Row := (Twin.Branch.example_both b).choose
def catalog : Fin 5 ⊕ Bool→Row:=Sum.elim classic branches

theorem size (i) : sizes (catalog i) 0=(1,1) := by
  rcases i with i|b
  · exact (realized0 _).choose_spec.2
  exact (Twin.Branch.example_both b).choose_spec.1.2.1
theorem shape (i : Fin 5) : profile (catalog (.inl i))=(data0 (Fin.castLE (by decide) i)).1.1 :=
  congrArg (fun u=>u.1.1) (realized0 _).choose_spec.1
theorem exhausted (h₁ : Opposite) (h₂ : Equal) (hx : sizes x 0=(1,1)) :
    ∃i,ConnectedComponents.mk x=ConnectedComponents.mk (catalog i) := by
  rcases Pairs.One.types x with h|h|h|h|⟨k,l,h,hs⟩
  · exact ⟨.inl 0,Fence.row_only h (Fence.Pop.of_profile (catalog (.inl 0)).2.1
       (show profile (catalog (.inl 0))=(1,0,2,0) from shape 0) rfl) hx (size (.inl 0))⟩
  · exact ⟨.inl 2,Fence.Crowd.mixed_single h (shape 2) hx (size (.inl 2))⟩
  · exact ⟨.inl 3,Fence.Crowd.Three.same h (shape 3)⟩
  · exact ⟨.inl 1,SecWeak.row_one h (shape 1) (congrArg Prod.snd hx) (congrArg Prod.snd (size (.inl 1)))⟩
  have hu := x.2.1
  have hf := Zeros.finite (regular_of_mem hu) (simple_of_mem hu)
  have hd : 0<det x 0 := by linarith only [(occupied_focus x.2.2.2.2.2.1).2,sq_nonneg (tr x 0)]
  have ht : 0<tr x 0 := zero_lt_one.trans_eq x.2.2.2.1.2.symm
  have hp : 0<(Zeros.sources x).ncard :=
    (ncard_pos (hf.subset (fun _ h=>h.1))).mpr ⟨0,x.2.2.2.1.1,hd,ht⟩
  have hk : 0<k:=by simp only [profile,Zeros.counts,Prod.mk.injEq] at h;omega
  rcases (show (k=1∧l=1)∨(k=2∧l=0) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨.inl 4,h₁ _ _ h (shape 4) hx (size (.inl 4))⟩
  obtain ⟨b,y,hy,hz⟩:=h₂ ⟨x,h,hx,rfl⟩
  exact ⟨.inr b,hz.symm.trans (hy.component (Twin.Branch.example_both b).choose_spec.2)⟩

theorem seven (h₁ : Opposite) (h₂ : Equal) : bins 1 equalCounts (1,1)=7 := by
  apply le_antisymm _ one
  let F : (Fin 5 ⊕ Bool) → layer 1 equalCounts (1,1) := fun i=>⟨ConnectedComponents.mk (catalog i),catalog i,rfl,size i⟩
  have he : Function.Surjective F := by
    rintro ⟨_,x,rfl,hx⟩
    obtain ⟨i,hi⟩:=exhausted h₁ h₂ hx
    exact ⟨i,Subtype.ext hi.symm⟩
  refine (Cardinal.mk_le_of_surjective he).trans ?_
  norm_num [Cardinal.mk_sum,Cardinal.mk_fintype]
theorem thirteen (h₁ : Opposite) (h₂ : Equal) : countOne 1=13 := by
  refine le_antisymm ((layers 1).trans ?_) plus_thirteen
  rw [seven h₁ h₂,Pairs.One.exact_six,Ascend.no_triple]
  norm_num
end Chambers.OneOrbit.Plus
