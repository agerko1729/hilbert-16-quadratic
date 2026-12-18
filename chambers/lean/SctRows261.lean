import SctCool261
import SecRow261
import PairsTen261

/-! The resolved part of the three-direction one-saddle
    row, in the centered clockwise source quotient. -/
open Set
noncomputable section
namespace Chambers.Sct
open Chambers.Affine
open SecWeak (rotor_flip profile_flip)
abbrev Row := sourceFields (-1) equalCounts

theorem row_spec (x : Row) (h : profile x=(3,1,1,0)) :
    let f := reflect x
    f∈U ∧ Node.Source f 0 ∧ Wheel.Rotor f ∧ angularTag f=3 ∧ leadingTag f=0 ∧ sizes f 0=sizes x 0 := by
  let f := reflect x
  have hf : f∈U := (reflect_U _).mpr x.2.1
  have hr : Wheel.Rotor f := rotor_flip x.2.2.2.1.1 x.2.2.2.2.1
  have he : profile f=(3,1,1,0) := (profile_flip x).trans h
  have hs : (Zeros.sources f).ncard=1 := congrArg (fun z => z.2.2.1) he
  have hn : (Zeros.sinks f).ncard=0 := congrArg (fun z => z.2.2.2) he
  have hk : (Zeros.saddles f).ncard=1 := congrArg (fun z => z.2.1) he
  have hi := (Zeros.profile_index hf).2
  have hl : leadingTag f=0 := by rw [←hi,hs,hn,hk];norm_num
  have hsize : sizes f 0=sizes x 0 := by simpa [flipY_zero] using (sizes_reflect x 0).symm
  have ho : occupied f 0 := occupied_iff.mpr (by rw [hsize];exact occupied_iff.mp x.2.2.2.2.2.1)
  obtain ⟨p,hp⟩ := Node.find_source hf hs hn
  have h₀ : p=0 := by
    by_contra hn
    have hpos := (occupied_focus ho).2
    linarith only [hpos,sq_nonneg (tr f 0),hp.2.2.2 _ hr.base (Ne.symm hn)]
  rw [h₀] at hp
  exact ⟨hf,hp,hr,congrArg Prod.fst he,hl,hsize⟩

theorem row_component {x y : Row} (h : JoinedIn U x.val y.val) :
    ConnectedComponents.mk x=ConnectedComponents.mk y := by
  have he : ConnectedComponents.mk (display (false,false) x) =
      ConnectedComponents.mk (display (false,false) y) := mk_eq_of_joined h.joined_subtype
  rw [←(display_cont _).connectedComponentsMap_mk x,←(display_cont _).connectedComponentsMap_mk y] at he
  have hh := Capture.upper.expand_bijective.1 (a₁:=.inr (.inl ((false,false),.inr (ConnectedComponents.mk x))))
    (a₂:=.inr (.inl ((false,false),.inr (ConnectedComponents.mk y)))) he
  exact Sum.inr.inj (congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj hh)))


variable {x y : Row}

def doubles : Set Row := {x | profile x=(3,1,1,0) ∧ (sizes x 0).2=2}
def singles : Set Row := {x | profile x=(3,1,1,0) ∧ (sizes x 0)=(1,1)}

theorem dichotomy (hx : x∈doubles) : Positive (reflect x) ∨ Positive (-x.val) := by
  obtain ⟨hf,hs,hr,ha,hl,he⟩ := row_spec x hx.1
  have hv : 1<(field (reflect x)).cycles.encard := by
    change 1<(sizes (reflect x) 0).1
    rw [he,x.2.2.2.2.2.2,hx.2];norm_num
  simpa only [reverse,reflect_neg,reflect_twice] using sides hf hr ha hl hv

theorem row_front (hx : x∈doubles) (hy : y∈doubles) (h : Positive (reflect x)) (k : Positive (reflect y)) :
    ConnectedComponents.mk x=ConnectedComponents.mk y := by
  obtain ⟨hf,hs,_,_,hl,he⟩ := row_spec x hx.1
  obtain ⟨hg,ht,_,_,hm,hh⟩ := row_spec y hy.1
  have hv := (h.covers hf hs hl (by rw [he];exact hx.2)).unique (k.covers hg ht hm (by rw [hh];exact hy.2))
  apply row_component
  simpa [orient,reflect_twice] using orient_joined (false,true) hv

theorem row_reduce (hx : x∈singles) (h : Positive (reflect x)) : Base.accessible (reflect x) := by
  obtain ⟨hf,hs,_,_,hl,he⟩ := row_spec x hx.1
  exact h.single hf hs hl (he.trans hx.2)

theorem row_cool (h : Base.negativeAccess (reflect x)) (k : Base.negativeAccess (reflect y)) :
    ConnectedComponents.mk x=ConnectedComponents.mk y := by
  apply row_component
  simpa [orient,reflect_twice] using orient_joined (false,true) (h.unique k)

theorem row_two_lower : 2≤(ConnectedComponents.mk '' doubles).encard := by
  obtain ⟨x,hx,he⟩ := Pairs.Ten.observed 2
  obtain ⟨y,hy,hf⟩ := Pairs.Ten.observed 3
  have hn : ConnectedComponents.mk x≠ConnectedComponents.mk y := by
    intro h
    have hh := Pairs.invariant h
    rw [hx,hy] at hh
    exact (by decide : (2:Fin 10)≠3) (Pairs.Ten.distinct hh)
  rw [←encard_pair hn]
  apply encard_mono
  exact pair_subset (mem_image_of_mem _ ⟨congrArg Prod.fst hx,congrArg Prod.snd he⟩)
    (mem_image_of_mem _ ⟨congrArg Prod.fst hy,congrArg Prod.snd hf⟩)

end Chambers.Sct
