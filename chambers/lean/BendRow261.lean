import BendSame261
import SecTwoRow261

/-! Exactly two clockwise normalized chambers with one direction
    at infinity, four finite equilibria of total index zero and
    two periodic orbits in one nest. -/
open Set
noncomputable section
namespace Chambers.Flank
open Chambers.Affine
variable {x y z : Row}

def doubles : Set Row := {x | ∃ k l : ℕ,profile x=(1,2,k,l) ∧ k+l=2 ∧ sizes x 0=(2,2)}

def follows (x : Row) (i : Bool) : Prop :=
  ∃v:Well,∃t,v.p≠1 ∧ v.Full t ∧ v.g=(if i then 1 else -1) ∧ JoinedIn U x.val (-v.F t)

theorem row_reaches (h : x∈doubles) : ∃i,follows x i := by
  obtain ⟨k,l,hp,hs,hn⟩ := h
  obtain ⟨v,t,hu,hv,hj⟩ := display_ne hp hs hn
  rcases (unit_iff _).mp hv.1.unit with he|he
  · exact ⟨true,v,t,hu,hv,he,hj⟩
  exact ⟨false,v,t,hu,hv,he,hj⟩

theorem row_pair {i : Bool} (hx : follows x i) (hy : follows y i) :
    ConnectedComponents.mk x=ConnectedComponents.mk y := by
  obtain ⟨v,t,hv,h,h₁,hx⟩ := hx
  obtain ⟨w,s,hw,k,h₂,hy⟩ := hy
  exact SecWeak.row_component ((hx.trans (h.same k hv hw (h₁.trans h₂.symm))).trans hy.symm)

theorem row_alternative (hx : x∈doubles) (hy : y∈doubles) (hz : z∈doubles)
    (he : ConnectedComponents.mk y≠ConnectedComponents.mk z) :
    ConnectedComponents.mk x=ConnectedComponents.mk y ∨ ConnectedComponents.mk x=ConnectedComponents.mk z := by
  obtain ⟨a,ha⟩ := row_reaches hx
  obtain ⟨b,hb⟩ := row_reaches hy
  obtain ⟨c,hc⟩ := row_reaches hz
  by_cases h : a=b
  · exact .inl (row_pair (h ▸ ha) hb)
  by_cases k : a=c
  · exact .inr (row_pair (k ▸ ha) hc)
  have e : b=c := by cases a <;> cases b <;> cases c <;> simp_all
  exact (he (row_pair (e ▸ hb) hc)).elim

theorem row_witness (a : Bool) :
    ∃ x∈doubles,Pairs.label x=((1,2,1,1),(a,false,false,false)) := by
  have h : Pairs.sees 1 2 ((1,2,1,1),(a,false,false,false)) := by
    cases a
    · exact Pairs.One.observed 5
    exact Pairs.One.observed 4
  obtain ⟨x,hx,he⟩ := h
  exact ⟨x,⟨1,1,congrArg Prod.fst hx,rfl,he⟩,hx⟩

def bit (x : Row) := (Pairs.label x).2.1

theorem row_traces (hx : x∈doubles) (hy : y∈doubles) (hk : bit x=bit y) :
    ConnectedComponents.mk x=ConnectedComponents.mk y := by
  obtain ⟨z,hz,hb⟩ := row_witness (!bit x)
  have he : bit x≠bit z := by
    have he : bit z=(!bit x) := congrArg (fun u => u.2.1) hb
    rw [he];cases bit x <;> decide
  have hn : ConnectedComponents.mk x≠ConnectedComponents.mk z :=
    fun h => he (congrArg (fun u => u.2.1) (Pairs.invariant h))
  have hm : ConnectedComponents.mk y≠ConnectedComponents.mk z :=
    fun h => he (hk.trans (congrArg (fun u => u.2.1) (Pairs.invariant h)))
  exact (row_alternative hx hy hz hm).resolve_right hn

theorem row_label (hx : x∈doubles) : Pairs.label x=((1,2,1,1),(bit x,false,false,false)) := by
  obtain ⟨y,hy,he⟩ := row_witness (bit x)
  have h : bit y=bit x := congrArg (fun u => u.2.1) he
  exact (Pairs.invariant (row_traces hx hy h.symm)).trans he

theorem row_two_exact : (ConnectedComponents.mk '' doubles).encard=2 := by
  obtain ⟨x,hx,he⟩ := row_witness false
  obtain ⟨y,hy,hf⟩ := row_witness true
  have hn : ConnectedComponents.mk x≠ConnectedComponents.mk y := by
    intro h
    have hh := Pairs.invariant h
    rw [he,hf] at hh
    simpa using congrArg (fun u => u.2.1) hh
  rw [show ConnectedComponents.mk '' doubles={ConnectedComponents.mk x,ConnectedComponents.mk y} by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩;exact row_alternative hz hx hy hn
    rintro _ (rfl|rfl)
    · exact mem_image_of_mem _ hx
    exact mem_image_of_mem _ hy,encard_pair hn]

end Chambers.Flank
