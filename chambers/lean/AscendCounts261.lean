import AscendStamp261
import OuterFull261

/-! Conversion of the remaining global reach assertions to
equalities in the three-direction saturated layers. -/
open Set
noncomputable section
namespace Chambers.Ascend
open Chambers.Affine

def Reaches (n : ℕ∞) := ∀ (x : U) (m : Plane), (x.val,m)∈Bautin.Lane →
  angularTag x.val=3 → (field x).cycles.encard=n → ConnectedComponents.mk x∈Bautin.attached

theorem source_three {f : Coeff} (hs : sigma f= -1) : angularTag f=3 := by
  rcases angularTag_cases f with h|h
  · norm_num [sigma,h] at hs
  exact h

theorem isolated_eq {x y : sourceFields (-1) equalCounts}
    (h : ConnectedComponents.mk (display (false,false) x)=ConnectedComponents.mk (display (false,false) y)) :
    ConnectedComponents.mk x=ConnectedComponents.mk y := by
  rw [←(display_cont _).connectedComponentsMap_mk x,←(display_cont _).connectedComponentsMap_mk y] at h
  have hh := Capture.upper.expand_bijective.1 (a₁:=.inr (.inl ((false,false),.inr (ConnectedComponents.mk x))))
    (a₂:=.inr (.inl ((false,false),.inr (ConnectedComponents.mk y)))) h
  exact Sum.inr.inj (congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj hh)))

theorem minus_same {x y : sourceFields (-1) unequalCounts} {a b : Bool}
    (h : ConnectedComponents.mk (display (a,a) x)=ConnectedComponents.mk (display (b,b) y)) :
    ConnectedComponents.mk x=ConnectedComponents.mk y := by
  rw [←(display_cont _).connectedComponentsMap_mk x,←(display_cont _).connectedComponentsMap_mk y] at h
  have hh := Capture.upper.expand_bijective.1 (a₁:=.inr (.inr (a,.inr (ConnectedComponents.mk x))))
    (a₂:=.inr (.inr (b,.inr (ConnectedComponents.mk y)))) h
  exact Sum.inr.inj (congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj hh)))

theorem minus_three (h : Reaches 3) : bins (-1) equalCounts (3,3)=6 := by
  let T := layer (-1) equalCounts (3,3)
  have hs : ∀ c : T, ∃ (x : sourceFields (-1) equalCounts) (i : Fin 6),
      ConnectedComponents.mk x=c.val ∧ ConnectedComponents.mk (display (false,false) x)=(Bautin.nameOf (.inl i)).val := by
    intro c
    obtain ⟨x,hc,hx⟩ := c.2
    let y := display (false,false) x
    have hn : (field y).cycles.encard=3 := congrArg Prod.fst hx
    have hi := source_lane x (by rw [hx])
    obtain ⟨i,he⟩ := Bautin.attached_triple (h y 0 hi (source_three x.2.2.1) hn) hn
    exact ⟨x,i,hc,he⟩
  choose x i hx hi using hs
  have he : Function.Injective i := by
    intro a b hab
    apply Subtype.ext
    rw [←hx a,←hx b]
    apply isolated_eq
    rw [hi a,hi b,hab]
  apply le_antisymm _ Pairs.six_triples
  exact (Cardinal.mk_le_of_injective he).trans_eq (by simp)

theorem minus_four (h : Reaches 4) :
    bins (-1) unequalCounts (4,3)=1 ∧ bins (-1) unequalCounts (4,1)=1 := by
  obtain ⟨u,v,hu,hv⟩ := Opposite.large_both
  have key (x : sourceFields (-1) unequalCounts) (hx : sizes x 0=(4,3)) :
      ConnectedComponents.mk (display (false,false) x)=(Bautin.nameOf (.inr true)).val := by
    let y := display (false,false) x
    have hn : (field y).cycles.encard=4 := congrArg Prod.fst hx
    have ha : angularTag y.val=3 := source_three x.2.2.1
    exact Bautin.attached_four (h y 0 (source_lane x (by rw [hx])) ha hn) hn ha
  have hb (x : sourceFields (-1) unequalCounts) (hx : sizes x 0=(4,1)) :
      ∃ a, ConnectedComponents.mk (display (a,a) x)=reflectComponent (Bautin.nameOf (.inr true)).val := by
    obtain ⟨a,m,hm⟩ := companion x hx
    let y := display (a,!a) x
    have hi : angularTag y.val=3 := source_three ((orient_sign _ _).trans x.2.2.1)
    have hn : (field y).cycles.encard=4 := congrArg Prod.fst ((sizes_orient (a,!a) x 0).trans hx)
    have hc := Bautin.attached_four (h y m hm hi hn) hn hi
    have hh := congrArg reflectComponent hc
    exact ⟨a,by simpa only [y,reflectComponent_mk,reflected_display] using hh⟩
  have he : layer (-1) unequalCounts (4,3)={ConnectedComponents.mk u} := by
    ext c
    constructor
    · rintro ⟨x,rfl,hx⟩
      exact minus_same ((key x hx).trans (key u hu).symm)
    rintro rfl
    exact ⟨u,rfl,hu⟩
  have hf : layer (-1) unequalCounts (4,1)={ConnectedComponents.mk v} := by
    ext c
    constructor
    · rintro ⟨x,rfl,hx⟩
      obtain ⟨a,ha⟩ := hb x hx
      obtain ⟨b,hb'⟩ := hb v hv
      exact minus_same (ha.trans hb'.symm)
    rintro rfl
    exact ⟨v,rfl,hv⟩
  simp [bins,he,hf]

end Chambers.Ascend
