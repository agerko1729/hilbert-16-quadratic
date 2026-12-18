import RichCovered261
import OneOrbit261
/-! Single-orbit fields with one angular direction, two finite
saddles and a source and a sink, marked at the source. -/
open Set
noncomputable section
namespace Chambers.Twin.Branch.Mixed
open Chambers.Affine
variable {x y:Row}
theorem align (hx:profile x=(1,2,1,1)) (hn:sizes x 0=(1,1)) :
    ∃a:Pair,∃e,JoinedIn U (reflect x) (a.form e) ∧ JoinedIn Pair.mixed (a.ride 1 e) stop := by
  obtain ⟨a,e,h,hu,hj⟩:=simplex hx hn
  exact ⟨a,e,hu,hj.trans (pure_join h)⟩
theorem same (hx:profile x=(1,2,1,1)) (hn:sizes x 0=(1,1))
    (hy:profile y=(1,2,1,1)) (hm:sizes y 0=(1,1)) :
    ConnectedComponents.mk x=ConnectedComponents.mk y := by
  obtain ⟨a,e,h,h₁⟩:=align hx hn
  obtain ⟨b,d,k,h₂⟩:=align hy hm
  have he:=TraceWall.joins (h₁.trans h₂.symm) h.target_mem k.target_mem
  have hj:=orient_joined (false,true) ((h.trans he).trans k.symm)
  change JoinedIn U (reflect (reflect x)) (reflect (reflect y)) at hj
  rw [reflect_twice,reflect_twice] at hj
  exact SecWeak.row_component hj
def included : Set (CenteredComponents 1 equalCounts) :=
  {z | ∃ x : Row,profile x=(1,2,1,1) ∧ sizes x 0=(1,1) ∧ ConnectedComponents.mk x=z}
theorem exact_one : included.encard=1 := by
  obtain ⟨x,hx,hn⟩:=OneOrbit.realized0 4
  have hh:profile x=(1,2,1,1):=congrArg (fun a:OneOrbit.Label=>a.1.1) hx
  have he:included={ConnectedComponents.mk x}:=by
    ext z
    constructor
    · rintro ⟨y,hy,hm,rfl⟩
      exact mem_singleton_iff.mpr (same hy hm hh hn)
    rintro rfl
    exact ⟨x,hh,hn,rfl⟩
  rw [he,encard_singleton]
end Chambers.Twin.Branch.Mixed