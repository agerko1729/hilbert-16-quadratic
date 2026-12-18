import TurnRegular261
import Expansion261

/-!
# Exhaustion of the first nine chambers without a periodic orbit

Three have no positive-index affine zero. Six have one positive
index. Here foci are included, without any node hypothesis.
-/
open Set Function
noncomputable section
namespace Chambers
open Chambers.Affine Chambers.Wheel

theorem noOrbit_iff_sphere (f : Coeff) : NoOrbit f ↔ (sphereOrbits f).encard = 0 := by
  rw [encard_eq_zero,eq_empty_iff_forall_notMem]
  exact ⟨fun h _ ⟨z,T,hz,_⟩ => h _ _ hz,fun h z T hz => h _ ⟨z,T,hz,rfl⟩⟩

theorem noOrbit_iff_empty {f : Coeff} (hf : f ∈ U) : NoOrbit f ↔ f ∈ emptySubset := by
  rw [noOrbit_iff_sphere,sphere_count_eq (nonneutral hf),encard_eq_zero]
  exact ⟨fun h => ⟨hf,h⟩,fun h => h.2⟩

theorem noOrbit_eq {f g : U} (h : ConnectedComponents.mk f = ConnectedComponents.mk g) :
    NoOrbit f ↔ NoOrbit g := by
  have he : (sphereOrbits f).encard = (sphereOrbits g).encard :=
    Capture.count_constant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      (ConnectedComponents.coe_eq_coe'.mp h) mem_connectedComponent
  rw [noOrbit_iff_sphere,noOrbit_iff_sphere,he]

/-- Full chambers without a closed orbit and with exactly k finite
positive-index equilibria. -/
def emptyWith (k : ℕ) : Set (ConnectedComponents U) :=
  {c | ∃ f : U, NoOrbit f ∧ (config f).1 = k ∧ ConnectedComponents.mk f = c}

theorem emptyWith_iff (k : ℕ) (f : U) : ConnectedComponents.mk f ∈ emptyWith k ↔
    NoOrbit f ∧ (config f).1 = k := by
  constructor
  · rintro ⟨g,hn,hg,he⟩
    exact ⟨(noOrbit_eq he).mp hn,by rw [←config_eq he]; exact hg⟩
  · exact fun h => ⟨f,h.1,h.2,rfl⟩

theorem emptyWith_disjoint {i j : ℕ} (h : i ≠ j) : Disjoint (emptyWith i) (emptyWith j) := by
  apply Set.disjoint_left.mpr
  rintro c ⟨f,_,hf,rfl⟩ hj
  exact h (hf.symm.trans ((emptyWith_iff j f).mp hj).2)

theorem emptyWith_zero : emptyWith 0 = noPositiveComponents := by
  ext c
  exact ⟨fun ⟨f,_,hf,hc⟩ => ⟨f,hf,hc⟩,fun ⟨f,hf,hc⟩ =>
    ⟨f,fun _ _ => no_orbit_without_positive f.2 hf,hf,hc⟩⟩

theorem emptyWith_one : emptyWith 1 = Node.meeting U := by
  ext c
  constructor
  · rintro ⟨f,hn,hp,rfl⟩
    obtain ⟨g,hg,hj⟩ := Node.reach f.2 hp hn
    exact ⟨⟨g,hj.target_mem⟩,hg,Node.component_of_joined hj.symm⟩
  · rintro ⟨f,hf,rfl⟩
    exact ⟨f,fun _ _ => Node.no_orbit hf,Node.one_positive hf,rfl⟩

theorem empty_single_classify {f g : U} (hn : NoOrbit f) (hn' : NoOrbit g)
    (hp : (config f).1 = 1) (hp' : (config g).1 = 1) :
    ConnectedComponents.mk f = ConnectedComponents.mk g ↔ profile f = profile g := by
  refine ⟨profile_eq,?_⟩
  intro he
  have hx := (emptyWith_iff 1 f).mpr ⟨hn,hp⟩
  have hy := (emptyWith_iff 1 g).mpr ⟨hn',hp'⟩
  rw [emptyWith_one] at hx hy
  obtain ⟨a,ha,h₁⟩ := hx
  obtain ⟨b,hb,h₂⟩ := hy
  exact h₁.symm.trans (((Node.chamber_iff ha hb).mpr
    ((profile_eq h₁).trans (he.trans (profile_eq h₂).symm))).trans h₂)

theorem exactly_six_empty_single : (emptyWith 1).encard = 6 := by
  rw [emptyWith_one,Node.exactly_six_meeting_node]

theorem exactly_nine_empty_small : (emptyWith 0 ∪ emptyWith 1).encard = 9 := by
  rw [emptyWith_zero,emptyWith_one,Node.exactly_nine_meeting_zero_or_node]

namespace Affine

def emptyPart (k : ℕ) : Set (ConnectedComponents emptySubset) :=
  {c | ∃ f : emptySubset, (config f).1 = k ∧ ConnectedComponents.mk f = c}

theorem emptyMap_injective : Injective emptyMap_cont.connectedComponentsMap := by
  intro a b h
  exact Sum.inl.inj (Capture.upper.expand_bijective.1 (a₁:=.inl a) (a₂:=.inl b) h)

theorem emptyPart_image (k : ℕ) : emptyMap_cont.connectedComponentsMap '' emptyPart k = emptyWith k := by
  ext c
  constructor
  · rintro ⟨_,⟨f,hf,rfl⟩,rfl⟩
    rw [Continuous.connectedComponentsMap_mk]
    exact ⟨emptyMap f,(noOrbit_iff_empty f.2.1).mpr f.2,hf,rfl⟩
  · rintro ⟨f,hn,hf,rfl⟩
    let g : emptySubset := ⟨f.val,(noOrbit_iff_empty f.2).mp hn⟩
    exact ⟨_,⟨g,hf,rfl⟩,emptyMap_cont.connectedComponentsMap_mk g⟩

theorem emptyPart_encard (k : ℕ) : (emptyPart k).encard = (emptyWith k).encard := by
  rw [←emptyPart_image,emptyMap_injective.encard_image]

theorem emptyPart_first_two : (emptyPart 0).encard = 3 ∧ (emptyPart 1).encard = 6 := by
  rw [emptyPart_encard,emptyPart_encard,emptyWith_zero,exactly_three_without_positive,exactly_six_empty_single]
  exact ⟨rfl,rfl⟩

end Affine
end Chambers
