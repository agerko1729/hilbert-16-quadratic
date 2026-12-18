import AscendOne261

/-! Re-marking the opposite nest in a four-cycle component. -/
open Set
noncomputable section
namespace Chambers.Ascend
open Chambers.Affine
variable {s : ℝ}

theorem reflected_display (a : Bool) (x : sourceFields s unequalCounts) :
    reflected (display (a,!a) x)=display (a,a) x := by
  apply Subtype.ext
  cases a <;> simp [reflected,display,orient,reflect_twice]

theorem companion (x : sourceFields s unequalCounts) (hx : sizes x 0=(4,1)) :
    ∃ a : Bool, ∃ m, ((display (a,!a) x).val,m)∈Bautin.Lane := by
  have htot : (field x).cycles.encard=4 := congrArg Prod.fst hx
  obtain ⟨p,_,_,_,_,_,hp,_⟩ := (FourCycles.theorem_1_1 (field x)).2.2 htot
  have hn : (sizes x p).2=3 := hp
  have ho : occupied x p := occupied_iff.mpr (by rw [hn];norm_num)
  obtain ⟨⟨a,b⟩,q,ht,hcw,hq⟩ := orient_source x.2.1 ho
  have he : a≠b := by
    rintro rfl
    obtain ⟨r,hr,hs⟩ := suitable_of_oriented ho ht hcw hq
    have hz := unique_clockwise hr.occ x.2.2.2.2.2.1 hr.clockwise x.2.2.2.2.1
    rw [hz,hx] at hs
    have hh : (1:ℕ∞)=3 := (congrArg Prod.snd hs).trans hn
    norm_num at hh
  have hv : b= !a := by cases a <;> cases b <;> simp_all
  subst b
  have hocc : occupied (orient (a,!a) x) q := occupied_iff.mpr (by rw [←hq,hn];norm_num)
  refine ⟨a,q,⟨(occupied_focus hocc).1,mul_pos ht zero_lt_one⟩,(display (a,!a) x).2,?_,?_⟩
  · simpa [wedge,act,display] using hcw (1,0) (by simp)
  change 3≤(sizes (orient (a,!a) x) q).2
  rw [←hq,hn]

theorem small_equal (x y : sourceFields 1 unequalCounts) (hx : sizes x 0=(4,1)) (hy : sizes y 0=(4,1)) :
    ConnectedComponents.mk x=ConnectedComponents.mk y := by
  have key (x : sourceFields 1 unequalCounts) (hx : sizes x 0=(4,1)) :
      ∃ a, ConnectedComponents.mk (display (a,a) x)=reflectComponent (Bautin.chosen (.inr .high)) := by
    obtain ⟨a,m,hm⟩ := companion x hx
    have hi : angularTag (display (a,!a) x).val=1 := source_tag ((orient_sign _ _).trans x.2.2.1)
    have hh := congrArg reflectComponent (one_identity (x:=display (a,!a) x) hm hi)
    exact ⟨a,by simpa only [reflectComponent_mk,reflected_display] using hh⟩
  obtain ⟨a,ha⟩ := key x hx
  obtain ⟨b,hb⟩ := key y hy
  exact same_dual (ha.trans hb.symm)

theorem plus_small : bins 1 unequalCounts (4,1)=1 := by
  obtain ⟨_,y,_,hy⟩ := ShiGeometry.realize
  have hh : sizes y 0=(4,1) := congrArg Prod.snd hy
  have he : layer 1 unequalCounts (4,1)={ConnectedComponents.mk y} := by
    ext c
    constructor
    · rintro ⟨x,rfl,hx⟩
      exact small_equal x y hx hh
    rintro rfl
    exact ⟨y,rfl,hh⟩
  simp [bins,he]

end Chambers.Ascend
