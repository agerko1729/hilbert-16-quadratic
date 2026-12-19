import SctRows261
import AscendCounts261
import CrowdNormalizedSix261
/-! Five profiles for single occupied nests with three directions at infinity. -/
open Set
noncomputable section
namespace Chambers.Last
open Chambers.Affine
abbrev Row:=Sct.Row
def pos (x : Coeff):ℕ:=(Zeros.sources x).ncard+(Zeros.sinks x).ncard
def sad (x : Coeff):ℕ:=(Zeros.saddles x).ncard
def sector (n a b:ℕ) : Set Row:={x | pos x=a ∧ sad x=b ∧ sizes x 0=((n:ℕ∞),(n:ℕ∞))}
def tally (n a b:ℕ) : ℕ∞:=(ConnectedComponents.mk '' sector n a b).encard
theorem above (x:Row):0<(Zeros.sources x).ncard:=by
  have hu := x.2.1
  have hf := Zeros.finite (regular_of_mem hu) (simple_of_mem hu)
  have hd : 0<det x 0 := by linarith only [(occupied_focus x.2.2.2.2.2.1).2,sq_nonneg (tr x 0)]
  have ht : 0<tr x 0 := zero_lt_one.trans_eq x.2.2.2.1.2.symm
  exact (ncard_pos (hf.subset (fun _ h=>h.1))).mpr ⟨0,x.2.2.2.1.1,hd,ht⟩
theorem types (x:Row): pos x=2 ∧ sad x=0 ∨ pos x=1 ∧ sad x=1 ∨
    pos x=3 ∧ sad x=1 ∨ pos x=2 ∧ sad x=2 ∨ pos x=1 ∧ sad x=3:=by
  have hi:=Ascend.source_three x.2.2.1
  have hp:=above x
  have hg := config_mem_positive x.2.1 (show 0<(config x).1 by change 0<(Zeros.sources x).ncard+_;omega)
  simp [config,toConfig,profile,Zeros.counts,positiveConfigs,hi] at hg
  simp [pos,sad]
  rcases hg with h|h|h|h|h
  · exact .inr (.inr (.inr (.inr h)))
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inl h
  exact .inr (.inr (.inl h))
theorem profile_of {x:Row} {n a b:ℕ} (h:x∈sector n a b) :
    ∃ k l, 0<k ∧ k+l=a ∧ profile x=(3,b,k,l):=
  ⟨_,_,above x,h.1,congrArg₂ (fun y z => (y,z,(Zeros.sources x).ncard,(Zeros.sinks x).ncard))
    (Ascend.source_three x.2.2.1) h.2.1⟩
theorem one {x:Row} {n b:ℕ} (h:x∈sector n 1 b) : profile x=(3,b,1,0):=by
  obtain ⟨k,l,hk,hl,he⟩:=profile_of h
  have hk':k=1:=by omega
  have hl':l=0:=by omega
  rwa [hk',hl'] at he
theorem two {x:Row} {n b:ℕ} (h:x∈sector n 2 b) : profile x=(3,b,2,0) ∨ profile x=(3,b,1,1):=by
  obtain ⟨k,l,hk,hl,he⟩:=profile_of h
  rw [he];simp only [Prod.mk.injEq,true_and];omega
end Chambers.Last