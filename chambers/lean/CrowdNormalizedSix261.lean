import SecTwoRow261
import BendRow261
import VaultRow261
import CrowdDoubleSame261
import CrowdSame261
import OvalOne261
/-! Exhaustion of the one-direction centered double
layer by the six lower-bound witnesses. -/
open Set
noncomputable section
namespace Chambers.Pairs.One
open Chambers.Affine
open SecWeak (Row)
variable {x : Row}

theorem types (x : Row) : Fence.Pop x ∨ profile x=(1,1,2,1) ∨ profile x=(1,1,3,0) ∨
    profile x=(1,1,1,0) ∨ ∃ k l,profile x=(1,2,k,l) ∧ k+l=2 := by
  have hi : angularTag x=1 := by
    have he := x.2.2.1
    by_contra hn
    norm_num [sigma,hn] at he
  have hu := x.2.1
  have hf := Zeros.finite (regular_of_mem hu) (simple_of_mem hu)
  have hd : 0<det x 0 := by linarith only [(occupied_focus x.2.2.2.2.2.1).2,sq_nonneg (tr x 0)]
  have ht : 0<tr x 0 := zero_lt_one.trans_eq x.2.2.2.1.2.symm
  have hp : 0<(Zeros.sources x).ncard :=
    (ncard_pos (hf.subset (fun _ h=>h.1))).mpr ⟨0,x.2.2.2.1.1,hd,ht⟩
  have hg := config_mem_positive hu (show 0<(config x).1 by change 0<(Zeros.sources x).ncard+_;omega)
  simp [config,toConfig,profile,Zeros.counts,positiveConfigs,hi,-ncard_eq_one] at hg
  rcases hg with hg|hg|hg|hg
  · left
    exact Fence.Pop.of_profile hu (by simp only [profile,Zeros.counts,hi,hg.2]) hg.1
  · rcases Fence.Crowd.row_types ⟨hi,hg.2,hg.1⟩ with hx|hx
    · exact .inr (.inr (.inl hx))
    exact .inr (.inl hx)
  · right;right;right;left
    simp only [profile,Zeros.counts,Prod.mk.injEq];omega
  right;right;right;right
  exact ⟨_,_,by simp only [profile,Zeros.counts,hi,hg.2],hg.1⟩

def exampleOf (i : Fin 6) : Row := (observed i).choose
theorem example_label (i : Fin 6) : label (exampleOf i)=data i := (observed i).choose_spec.1
theorem example_size (i : Fin 6) : sizes (exampleOf i) 0=(2,2) := (observed i).choose_spec.2

theorem exhausted (hx : sizes x 0=(2,2)) :
    ∃ i,ConnectedComponents.mk x=ConnectedComponents.mk (exampleOf i) := by
  have hp (i : Fin 6) : profile (exampleOf i)=(data i).1 := congrArg Prod.fst (example_label i)
  rcases types x with h|h|h|h|⟨k,l,h,h'⟩
  · exact ⟨0,Fence.Vault.row_only h (Fence.Pop.of_profile (exampleOf 0).2.1
      (show profile (exampleOf 0)=(1,0,1,1) from hp 0) rfl) hx (example_size 0)⟩
  · exact ⟨1,Fence.Crowd.double_same h (hp 1) (congrArg Prod.snd hx) (congrArg Prod.snd (example_size 1))⟩
  · have he : (field x).cycles.encard=2 := congrArg Prod.fst hx
    rw [Fence.Crowd.Three.count x.2.1 h] at he;norm_num at he
  · let i : Fin 6:=if SecWeak.bit x then 2 else 3
    have he : (data i).1=(1,1,1,0) ∧ (data i).2.1=SecWeak.bit x := by
      unfold i;cases SecWeak.bit x <;> exact ⟨rfl,rfl⟩
    refine ⟨i,SecWeak.row_traces ⟨h,congrArg Prod.snd hx⟩
      ⟨(hp i).trans he.1,congrArg Prod.snd (example_size i)⟩ ?_⟩
    exact ((congrArg (fun u=>u.2.1) (example_label i)).trans he.2).symm
  let i : Fin 6:=if Flank.bit x then 4 else 5
  have he : (data i).1=(1,2,1,1) ∧ (data i).2.1=Flank.bit x := by
    unfold i;cases Flank.bit x <;> exact ⟨rfl,rfl⟩
  refine ⟨i,Flank.row_traces ⟨k,l,h,h',hx⟩ ⟨1,1,(hp i).trans he.1,rfl,example_size i⟩ ?_⟩
  exact ((congrArg (fun u=>u.2.1) (example_label i)).trans he.2).symm

theorem exact_six : bins 1 equalCounts (2,2)=6 := by
  apply le_antisymm _ bound
  let G : Fin 6 → layer 1 equalCounts (2,2) :=
    fun i=>⟨ConnectedComponents.mk (exampleOf i),exampleOf i,rfl,example_size i⟩
  have he : Function.Surjective G := by
    rintro ⟨_,x,rfl,hx⟩
    obtain ⟨i,hi⟩ := exhausted hx
    exact ⟨i,Subtype.ext hi.symm⟩
  simpa [bins] using Cardinal.mk_le_of_surjective he
end Chambers.Pairs.One
