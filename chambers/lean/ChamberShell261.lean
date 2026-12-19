import ChamberLevel261
import OrbitLayer261

open Set Function
noncomputable section
namespace Chambers
open Chambers.Affine
namespace ByCount
variable {s:ℝ} {Q:ℕ∞×ℕ∞→Prop} {n:ℕ∞}

def front (s:ℝ) (Q:ℕ∞×ℕ∞→Prop) (n:ℕ∞):Set (CenteredComponents s Q):=
  {c|∃y:sourceFields s Q,ConnectedComponents.mk y=c∧(sizes y 0).1=n}
def block (s:ℝ) (Q:ℕ∞×ℕ∞→Prop) (n:ℕ∞):=Cardinal.mk (front s Q n)
def none (n:ℕ∞):Set (ConnectedComponents emptySubset):={_c|0=n}
theorem empty_mk (c:ConnectedComponents emptySubset):
    expand (.inl c)∈countComponents n↔c∈none n:=by
  obtain ⟨y,rfl⟩:=ConnectedComponents.surjective_coe c
  rw [expand,Continuous.connectedComponentsMap_mk,member]
  change (sphereOrbits y.val).encard=n↔0=n
  rw [sphere_count_eq (nonneutral y.2.1),y.2.2,encard_empty]

theorem display_mk (b:Bool×Bool) (y:sourceFields s Q):
    (display_cont b).connectedComponentsMap (ConnectedComponents.mk y)∈countComponents n↔(sizes y 0).1=n:=by
  rw [Continuous.connectedComponentsMap_mk,member,sphere_count_eq (nonneutral (display b y).2)]
  change (sizes (orient b y) (orientPt b 0)).1=n ↔ (sizes y 0).1=n
  rw [sizes_orient]
theorem centered_mk (b:Bool×Bool) (c:CenteredComponents s Q):
    (display_cont b).connectedComponentsMap c∈countComponents n↔c∈front s Q n:=by
  constructor
  · obtain ⟨x,rfl⟩:=ConnectedComponents.surjective_coe c
    exact fun h=>⟨x,rfl,(display_mk b x).mp h⟩
  rintro ⟨x,rfl,h⟩
  exact (display_mk b x).mpr h

abbrev Both (Q:ℕ∞×ℕ∞→Prop) (n:ℕ∞):=(front 1 Q n) ⊕ (front (-1) Q n)
def out : Both Q n → BothSigns Q:=Sum.map Subtype.val Subtype.val
theorem out_inj:Injective (out (Q:=Q) (n:=n)):=by
  rintro (x|x) (y|y) he
  · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj he))
  · cases he
  · cases he
  exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj he))
theorem out_ok (b:Bool×Bool) (c:Both Q n):bothMap b (out c)∈countComponents n:=by
  rcases c with c|c <;>exact (centered_mk b _).mpr c.2
theorem out_cover (b:Bool×Bool) (c:BothSigns Q) (h:bothMap b c∈countComponents n):∃x:Both Q n,out x=c:=by
  rcases c with c|c
  · exact ⟨.inl ⟨c,(centered_mk b _).mp h⟩,rfl⟩
  exact ⟨.inr ⟨c,(centered_mk b _).mp h⟩,rfl⟩
end ByCount

end Chambers
