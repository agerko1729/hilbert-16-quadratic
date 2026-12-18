import AscendSingle261
import AscendAngular261
import ShiLower261
import OrbitLayer261

/-! The clockwise saturated sector with one real direction meets
a single component. Shi's four-cycle representative shows that
the opposite nest is compulsory. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open Chambers.Affine
open Bautin (Lane)
variable {x : U} {m : Plane} {Q : ℕ∞ × ℕ∞ → Prop} {s : ℝ}

theorem one_identity (h : (x.val,m)∈Lane) (ha : angularTag x.val=1) :
    ConnectedComponents.mk x=Bautin.chosen (.inr .high) := by
  obtain ⟨z,hz,he⟩ := one_reach h ha
  have hl : ∀ᶠ w in 𝓝 z, angularTag w.1=angularTag z.1 :=
    continuousAt_fst.eventually (Hopf.angular_persists (Bautin.simple hz).infinite)
  obtain ⟨w,hw,hL,hx⟩ := mem_closure_iff_nhds.mp he _ hl
  have hh := hw.symm.trans ((tags_eq hx).1.trans ha)
  exact (Bautin.chosen_iff _ (Bautin.only_high hz hh)).mp he

theorem source_lane (y : sourceFields s Q) (hn : 3≤(sizes y 0).2) : (y.val,0)∈Lane := by
  obtain ⟨he,_,⟨hz,ht⟩,hw,_⟩ := y.property
  refine ⟨⟨hz,?_⟩,he,?_,hn⟩
  · change 0<tr y.val 0*1;rw [ht];norm_num
  simpa [wedge,act] using hw (1,0) (by simp)

theorem source_tag {f : Coeff} (hs : sigma f=1) : angularTag f=1 := by
  by_contra hn
  norm_num [sigma,hn] at hs

theorem source_one (y : sourceFields 1 Q) (hn : 3≤(sizes y 0).2) :
    ConnectedComponents.mk (display (false,false) y)=Bautin.chosen (.inr .high) :=
  one_identity (x:=display (false,false) y) (source_lane y hn) (source_tag y.property.2.1)

theorem same_dual {x y : sourceFields 1 unequalCounts} {a b : Bool}
    (h : ConnectedComponents.mk (display (a,a) x)=ConnectedComponents.mk (display (b,b) y)) :
    ConnectedComponents.mk x=ConnectedComponents.mk y := by
  rw [←(display_cont _).connectedComponentsMap_mk x,←(display_cont _).connectedComponentsMap_mk y] at h
  have hh := Capture.upper.expand_bijective.1 (a₁:=.inr (.inr (a,.inl (ConnectedComponents.mk x))))
    (a₂:=.inr (.inr (b,.inl (ConnectedComponents.mk y)))) h
  exact Sum.inl.inj (congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj hh)))

theorem not_isolated (x : sourceFields 1 equalCounts) : ¬3≤(sizes x 0).2 := by
  intro hn
  obtain ⟨y,_,hy,_⟩ := ShiGeometry.realize
  have hh : (sizes y 0).2=3 := congrArg (fun w => w.2.2) hy
  have h := (source_one x hn).trans (source_one y hh.ge).symm
  rw [←(display_cont _).connectedComponentsMap_mk x,←(display_cont _).connectedComponentsMap_mk y] at h
  have hh := Capture.upper.expand_bijective.1
    (a₁:=.inr (.inl ((false,false),.inl (ConnectedComponents.mk x))))
    (a₂:=.inr (.inr (false,.inl (ConnectedComponents.mk y)))) h
  cases Sum.inr.inj hh

theorem no_triple : bins 1 equalCounts (3,3)=0 := by
  have h : layer 1 equalCounts (3,3)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨x,_,hx⟩
    exact not_isolated x (by rw [hx])
  simp [bins,h]

theorem large_equal (x y : sourceFields 1 unequalCounts)
    (hx : (sizes x 0).2=3) (hy : (sizes y 0).2=3) :
    ConnectedComponents.mk x=ConnectedComponents.mk y :=
  same_dual ((source_one x hx.ge).trans (source_one y hy.ge).symm)

theorem plus_large : bins 1 unequalCounts (4,3)=1 := by
  obtain ⟨y,_,hy,_⟩ := ShiGeometry.realize
  have hh : sizes y 0=(4,3) := congrArg Prod.snd hy
  have he : layer 1 unequalCounts (4,3)={ConnectedComponents.mk y} := by
    ext c
    constructor
    · rintro ⟨x,rfl,hx⟩
      exact large_equal x y (congrArg Prod.snd hx) (congrArg Prod.snd hh)
    rintro rfl
    exact ⟨y,rfl,hh⟩
  simp [bins,he]

end Chambers.Ascend
