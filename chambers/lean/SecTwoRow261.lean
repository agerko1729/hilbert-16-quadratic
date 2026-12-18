import SecTwoOrbit261
import SecRow261
import PairsOne261

/-! Exactly two centered, clockwise source components
in the one-direction, one-saddle two-cycle row. The
witness flags separate the two components, so it is
unnecessary to match anchor names with witness signs. -/
open Set
noncomputable section
namespace Chambers.SecWeak
open Chambers.Affine
variable {x y z : Row}

def doubles : Set Row := {x | profile x=(1,1,1,0) ∧ (sizes x 0).2=2}

theorem row_reaches (h : x∈doubles) : SecPair.Face.reaches (reflect x) := by
  obtain ⟨hf,sf,rf,af,lf,ef⟩ := row_spec x h.1
  exact SecPair.covers hf sf rf (by rw [ef];exact h.2) lf af

theorem row_pair {i : Bool} (hx : SecPair.Face.leads (SecPair.Face.anchor i) (reflect x))
    (hy : SecPair.Face.leads (SecPair.Face.anchor i) (reflect y)) :
    ConnectedComponents.mk x=ConnectedComponents.mk y := by
  apply row_component
  simpa [orient,reflect_twice] using orient_joined (false,true) (SecPair.Face.same_anchor hx hy)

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
    ∃ x∈doubles,Pairs.label x=((1,1,1,0),(a,false,false,false)) := by
  have h : Pairs.sees 1 2 ((1,1,1,0),(a,false,false,false)) := by
    cases a
    · exact Pairs.One.observed 3
    exact Pairs.One.observed 2
  obtain ⟨x,hx,he⟩ := h
  exact ⟨x,⟨congrArg Prod.fst hx,congrArg Prod.snd he⟩,hx⟩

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

theorem row_two (hx : profile x=(1,1,1,0)) (hy : profile y=(1,1,1,0))
    (cx : (sizes x 0).2=2) (cy : (sizes y 0).2=2)
    (he : (Pairs.label x).2.1=(Pairs.label y).2.1) :
    ConnectedComponents.mk x=ConnectedComponents.mk y :=
  row_traces ⟨hx,cx⟩ ⟨hy,cy⟩ he

theorem row_label (hx : x∈doubles) : Pairs.label x=((1,1,1,0),(bit x,false,false,false)) := by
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

end Chambers.SecWeak
