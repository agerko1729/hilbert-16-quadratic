import DuplexBirth261

/-! A sample from each of the nine simultaneous Hopf bands.
Its finite profile and one cubic sign distinguish the band
after unfolding in the full field space. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Dual.Tied
open Chambers.Affine ChamberDoublePlane
variable {s : ℝ} {x : Point} {i : Label}

def examplePoint : Label → Point
  | none => (4,8,3)
  | some (.low,false) => (2,-1,-2)
  | some (.right,false) => (4,-7,-4)
  | some (.left,false) => (3/2,-7/4,-3/2)
  | some (.high,false) => (4,-13,-4)
  | some (.low,true) => (2,-1/4,-3)
  | some (.right,true) => (352,-864,-528)
  | some (.left,true) => (432/431,-54/431,-648/431)
  | some (.high,true) => (4,-31,-36)

def picture : Label → Profile
  | none => (1,2,1,1)
  | some (.low,k) => (if k then 3 else 1,0,1,1)
  | some (.right,k) => (if k then 3 else 1,1,1,2)
  | some (.left,k) => (if k then 3 else 1,1,2,1)
  | some (.high,k) => (if k then 3 else 1,2,1,1)

theorem worked (i : Label) : Test (examplePoint i).1 (examplePoint i).2.1 (examplePoint i).2.2 (picture i) := by
  rcases i with _|⟨j,k⟩
  · exact row9
  cases k <;> cases j
  exacts [row1,row3,row2,row4,row5,row7,row6,row8]

theorem location (i : Label) : examplePoint i∈band i := by
  rcases i with _|⟨j,k⟩
  · norm_num [examplePoint,band]
  cases k <;> cases j <;>
    norm_num [examplePoint,band,ChamberDoublePlane.row,axis,signed,Esign,Jsign,E,J,K]

theorem color (h : x∈band i) : 0<x.2.1 ↔ i=none := by
  rcases i with _|⟨j,k⟩
  · exact iff_of_true h.2.1 rfl
  exact iff_of_false h.2.1.not_gt (by simp)
theorem concrete (i : Label) (he : Dual.sign (picture i)=s) :
    ∃ y : Fields s,Access y (examplePoint i) ∧ Hopf.row y=(picture i,2,1) ∧ (0<test y ↔ i=none) := by
  obtain ⟨y,hy,hv,hh⟩ := sample (worked i) he
  exact ⟨y,hy,hv,hh.trans (color (location i))⟩
theorem distinct : Function.Injective (fun i => (picture i,Option.isNone i)) := by
  change ∀ i j : Label, (picture i,Option.isNone i)=(picture j,Option.isNone j) → i=j
  decide
end Chambers.Dual.Tied
