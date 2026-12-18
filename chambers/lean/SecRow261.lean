import SecOccupy261
import NodeChamber261
import Expansion261

/-! The one-saddle row of the centered one-nest quotient. -/
open Set Function
noncomputable section
namespace Chambers.SecWeak
open Chambers.Affine
variable {f : Coeff} {p : Plane}

private theorem flip_iff : flipY p=0 ↔ p=0 := by
  nth_rw 1 [←flipY_zero]
  exact (show Injective flipY from (show Involutive flipY from flipY_twice).injective).eq_iff

theorem count_flip (f : Coeff) (Q : ℝ → ℝ → Prop) :
    {p | vel (reflect f) p=0 ∧ Q (det (reflect f) p) (tr (reflect f) p)}.ncard=
    {p | vel f p=0 ∧ Q (det f p) (tr f p)}.ncard := by
  let F := fun f => {p | vel f p=0 ∧ Q (det f p) (tr f p)}
  have he (f) (p) : flipY p∈F (reflect f) ↔ p∈F f := by
    simp only [F,mem_ofPred_eq,vel,reflect_hom,reflect_det,reflect_tr,flip_iff]
  have h : F (reflect f)=flipY '' F f := by
    ext p;constructor
    · intro h
      exact ⟨flipY p,(he f _).mp (by rwa [flipY_twice]),flipY_twice p⟩
    rintro ⟨q,hq,rfl⟩;exact (he f q).mpr hq
  change (F (reflect f)).ncard=(F f).ncard
  rw [h,ncard_image_of_injective _ (show Involutive flipY from flipY_twice).injective]

theorem profile_flip (f : Coeff) : profile (reflect f)=profile f := by
  have he : delta (reflect f)=delta f := by simp [delta,Binary.delta,reflect];ring
  have h₁ (g : Coeff) : angularTag g = if 0 < delta g then 3 else 1 := rfl
  have h₂ : (Zeros.saddles (reflect f)).ncard=(Zeros.saddles f).ncard := count_flip f fun d _ => d<0
  have h₃ : (Zeros.sources (reflect f)).ncard=(Zeros.sources f).ncard := count_flip f fun d t => 0<d ∧ 0<t
  have h₄ : (Zeros.sinks (reflect f)).ncard=(Zeros.sinks f).ncard := count_flip f fun d t => 0<d ∧ t<0
  rw [profile,profile,Zeros.counts,Zeros.counts,h₁,h₁,he,h₂,h₃,h₄]

theorem rotor_flip (hz : vel f 0=0) (hc : CW f 0) : Wheel.Rotor (reflect f) := by
  have h : vel (reflect f) (flipY 0)=flipY (vel f 0) := reflect_hom _ _ _
  rw [flipY_zero,hz,flipY_zero] at h
  refine ⟨h,fun p hp => ?_⟩
  have hh := hc (flipY p) (mt flip_iff.mp hp)
  rw [show Wheel.initial (reflect f) p= -wedge (flipY p) (act (jac f 0) (flipY p)) by
    simp [Wheel.initial,reflect,jac,act,flipY,wedge];ring]
  exact neg_pos.mpr hh

abbrev Row := sourceFields 1 equalCounts

theorem row_spec (x : Row) (h : profile x=(1,1,1,0)) :
    let f := reflect x
    f∈U ∧ Node.Source f 0 ∧ Wheel.Rotor f ∧ angularTag f=1 ∧ leadingTag f=0 ∧ sizes f 0=sizes x 0 := by
  let f := reflect x
  have hf : f∈U := (reflect_U _).mpr x.2.1
  have hr : Wheel.Rotor f := rotor_flip x.2.2.2.1.1 x.2.2.2.2.1
  have he : profile f=(1,1,1,0) := (profile_flip x).trans h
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
  have hh := Capture.upper.expand_bijective.1 (a₁:=.inr (.inl ((false,false),.inl (ConnectedComponents.mk x))))
    (a₂:=.inr (.inl ((false,false),.inl (ConnectedComponents.mk y)))) he
  exact Sum.inl.inj (congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj hh)))

theorem row_one {x y : Row} (hx : profile x=(1,1,1,0)) (hy : profile y=(1,1,1,0))
    (cx : (sizes x 0).2=1) (cy : (sizes y 0).2=1) :
    ConnectedComponents.mk x=ConnectedComponents.mk y := by
  obtain ⟨hf,sf,rf,af,lf,ef⟩ := row_spec x hx
  obtain ⟨hg,sg,rg,ag,lg,eg⟩ := row_spec y hy
  have hj := one_join hf sf rf (by rw [ef];exact cx) af lf hg sg rg (by rw [eg];exact cy) ag lg
  apply row_component
  simpa [orient,reflect_twice] using orient_joined (false,true) hj

end Chambers.SecWeak
