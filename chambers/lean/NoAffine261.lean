import Cusp261
import Profiles261
import Definite261

/-! The coefficient fields with no affine equilibrium lie in U exactly
when they are regular at infinity. There can be no hidden cycle or
separatrix circuit, even if several saddle directions are present. -/
open Set
noncomputable section
namespace Chambers

def NoAffine (f : Coeff) : Prop := ∀ p : Plane, vel f p ≠ 0

theorem NoAffine.direct {f : Coeff} (h : NoAffine f) (hl : LeadingRegular f) :
    ∃ a b, Direct a b f := by
  apply projection_exists
  intro z hz
  by_cases h' : z.2 = 0
  · rw [h']
    apply hl
    intro he
    exact hz (Prod.ext he h')
  rw [hom_affine h']
  exact smul_ne_zero (pow_ne_zero 2 h') (h _)

theorem NoAffine.regular_iff {f : Coeff} (h : NoAffine f) :
    f ∈ U ↔ ¬badInfinity f := by
  constructor
  · exact fun hu hi => no_event hu (.inr (.inl hi))
  · intro hi
    obtain ⟨hl,hd⟩ := (infinity_regular_iff f).mp hi
    obtain ⟨a,b,hp⟩ := h.direct hl
    exact hp.regular hd

theorem NoAffine.no_orbit {f : Coeff} (h : NoAffine f) (hf : f ∈ U)
    {z : ℝ → Space} {T : ℝ} : ¬ ClosedOrbit f z T := by
  obtain ⟨a,b,hp⟩ := h.direct (regular_of_mem hf)
  exact fun he => hp.no_orbit he

theorem NoAffine.iff_count {f : Coeff} (hf : f ∈ U) :
    NoAffine f ↔ (zeros f).ncard = 0 := by
  have ha := Zeros.finite (regular_of_mem hf) (simple_of_mem hf)
  rw [Set.ncard_eq_zero ha]
  exact (eq_empty_iff_forall_notMem (s:=zeros f)).symm

theorem NoAffine.invariant {f g : ↥U}
    (h : ConnectedComponents.mk f = ConnectedComponents.mk g) :
    NoAffine f ↔ NoAffine g := by
  have hc : IsLocallyConstant (fun u : ↥U => (zeros u.val).ncard) := by
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro u
    exact (continuous_subtype_val.tendsto u).eventually
      (Zeros.ncard_persists (regular_of_mem u.property) (simple_of_mem u.property))
  have he : (zeros f.val).ncard = (zeros g.val).ncard :=
    hc.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      (ConnectedComponents.coe_eq_coe'.1 h) mem_connectedComponent
  rw [NoAffine.iff_count f.property, NoAffine.iff_count g.property, he]

theorem path_component {f g : Coeff} (h : JoinedIn U f g) :
    ConnectedComponents.mk (⟨f,h.source_mem⟩:↥U) =
      ConnectedComponents.mk (⟨g,h.target_mem⟩:↥U) := mk_eq_of_joined h.joined_subtype

theorem path_angular {f g : Coeff} (h : JoinedIn U f g) : angularTag f = angularTag g :=
  (tags_eq (path_component h)).1

namespace DirectedPath

theorem center_mem {u : ℝ} (hu : u ≠ 0) : center u 0 ∈ U := by
  apply adjust_mem fixed_direct
  simp [cusp,hu]

def one : ↥U := ⟨center 1 0,center_mem (by norm_num)⟩
def three : ↥U := ⟨center (-1) 0,center_mem (by norm_num)⟩

theorem distinct : ConnectedComponents.mk one ≠ ConnectedComponents.mk three := by
  apply separated
  · change delta (adjust fixed 0 1 0) < 0
    rw [adjust_delta]
    norm_num [fixed,cusp]
  · change 0 < delta (adjust fixed 0 (-1) 0)
    rw [adjust_delta]
    norm_num [fixed,cusp]

end DirectedPath
end Chambers
