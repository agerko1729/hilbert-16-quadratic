import ShearNode261
import EllipticNode261
import NodeChamber261

/-!
# The matrix paths from a focus to a node

These paths preserve hyperbolicity of equilibria, not necessarily
cycle-discriminant regularity. The single-index component count in
this file is for the algebraic subspace allowing foci.
-/
open Set
noncomputable section
namespace Chambers.Node
open Chambers.Affine

theorem turn_to_node {f : Coeff} {p : Plane} (h : Source f p) (hf : Focus (jac f p))
    (hi : ¬badInfinity f) : ∃ g, At g p ∧ JoinedIn (turnRegion f p) f g := by
  rcases angularTag_cases f with hn|hn
  · exact Elliptic.reach h hf hi hn
  · exact Shear.reach h hf hi hn

def single : Set Coeff := {f | ¬badInfinity f ∧ ((∃ p, Source f p) ∨ ∃ p, Source (-f) p)}

theorem neg_algebraic {f : Coeff} (hf : f ∈ algebraic) : -f ∈ algebraic := by
  refine ⟨neg_infinity hf.1,?_⟩
  simpa using hf.2.symm

theorem neg_single {f : Coeff} (hf : f ∈ single) : -f ∈ single := by
  refine ⟨neg_infinity hf.1,?_⟩
  simpa using hf.2.symm

theorem algebraic_single : algebraic ⊆ single := by
  rintro f ⟨hi,⟨p,hp⟩|⟨p,hp⟩⟩
  · exact ⟨hi,.inl ⟨p,hp.source⟩⟩
  · exact ⟨hi,.inr ⟨p,hp.source⟩⟩

theorem single_goodFinite {f : Coeff} (hf : f ∈ single) : ¬badFinite f := by
  rcases hf.2 with ⟨p,hp⟩ | ⟨p,hp⟩
  · exact hp.goodFinite
  intro he
  exact hp.goodFinite (by simpa using scale_badFinite (c:= -1) (by norm_num) he)

theorem source_to_algebraic {f : Coeff} {p : Plane} (h : Source f p) (hi : ¬badInfinity f) :
    ∃ g ∈ algebraic, JoinedIn single f g := by
  by_cases hf : Focus (jac f p)
  · obtain ⟨g,hg,hj⟩ := turn_to_node h hf hi
    refine ⟨g,⟨hj.target_mem.1,.inl ⟨p,hg⟩⟩,hj.mono ?_⟩
    intro v hv
    exact ⟨hv.1,.inl ⟨p,hv.2.1⟩⟩
  exact ⟨f,⟨hi,.inl ⟨p,h.node hf⟩⟩,JoinedIn.refl ⟨hi,.inl ⟨p,h⟩⟩⟩

theorem single_to_algebraic {f : Coeff} (hf : f ∈ single) :
    ∃ g ∈ algebraic, JoinedIn single f g := by
  rcases hf.2 with ⟨p,hp⟩|⟨p,hp⟩
  · exact source_to_algebraic hp hf.1
  obtain ⟨g,hg,hj⟩ := source_to_algebraic hp (neg_infinity hf.1)
  have hi : (fun v : Coeff => -v) '' single ⊆ single := by
    rintro _ ⟨v,hv,rfl⟩; exact neg_single hv
  exact ⟨-g,neg_algebraic hg,by simpa using (hj.map continuous_neg.continuousOn).mono hi⟩

theorem profile_single {f g : ↥single}
    (he : ConnectedComponents.mk f = ConnectedComponents.mk g) : profile f = profile g :=
  (profile_persistence (Z:=single) (fun _ h => h.1) (fun _ h => single_goodFinite h))
    |>.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      (ConnectedComponents.coe_eq_coe'.mp he) mem_connectedComponent

theorem single_path {f g : Coeff} (hf : f ∈ single) (hg : g ∈ single)
    (he : profile f = profile g) : JoinedIn single f g := by
  obtain ⟨v,hv,h₁⟩ := single_to_algebraic hf
  obtain ⟨w,hw,h₂⟩ := single_to_algebraic hg
  have h₃ : profile f = profile v := profile_single (f:=⟨f,hf⟩) (g:=⟨v,h₁.target_mem⟩)
    (component_of_joined h₁)
  have h₄ : profile g = profile w := profile_single (f:=⟨g,hg⟩) (g:=⟨w,h₂.target_mem⟩)
    (component_of_joined h₂)
  have ht := joined hv hw (h₃.symm.trans (he.trans h₄))
  exact (h₁.trans (ht.mono algebraic_single)).trans h₂.symm

theorem single_count : ENat.card (ConnectedComponents single) = 6 := by
  have h : meeting single = univ := by
    apply eq_univ_of_forall
    intro c
    obtain ⟨f,rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨g,hg,hj⟩ := single_to_algebraic f.2
    exact ⟨⟨g,hj.target_mem⟩,hg,component_of_joined hj.symm⟩
  have hc := count_ambient algebraic_single fun _ _ he => profile_single he
  rwa [h,encard_univ] at hc

theorem source_reach_of_regular_turn {f : Coeff} {p : Plane} (h : Source f p)
    (hf : f ∈ U)
    (hturn : Focus (jac f p) → ∀ g ∈ turnRegion f p, Focus (jac g p) → g ∈ U) :
    ∃ g ∈ algebraic, JoinedIn U f g := by
  have hi : ¬badInfinity f := fun h => no_event hf (.inr (.inl h))
  by_cases hp : Focus (jac f p)
  · obtain ⟨g,hg,hj⟩ := turn_to_node h hp hi
    refine ⟨g,⟨hj.target_mem.1,.inl ⟨p,hg⟩⟩,hj.mono ?_⟩
    intro v hv
    by_cases hv' : Focus (jac v p)
    · exact hturn hp v hv hv'
    exact subset_U ⟨hv.1,.inl ⟨p,hv.2.1.node hv'⟩⟩
  exact ⟨f,⟨hi,.inl ⟨p,h.node hp⟩⟩,JoinedIn.refl hf⟩

end Chambers.Node
