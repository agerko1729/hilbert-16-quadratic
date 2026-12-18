import Signs261
import Zeros261
import Reach261
import Mathlib.Analysis.Convex.Topology
import Mathlib.SetTheory.Cardinal.Finite

/-! The profile gives a lower bound even without any orbit estimates.
The entries are real angular directions, finite saddles, sources and sinks. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers

abbrev Profile := ℕ × ℕ × ℕ × ℕ

def profile (f : Coeff) : Profile := (angularTag f, Zeros.counts f)

theorem counts_constant : IsLocallyConstant (fun u : ↥U => Zeros.counts u.val) := by
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro u
  exact (continuous_subtype_val.tendsto u).eventually
    (Zeros.counts_persist (regular_of_mem u.property) (simple_of_mem u.property)
      (trace_ne_zero u.property))

theorem profile_eq {a b : ↥U} (h : ConnectedComponents.mk a = ConnectedComponents.mk b) :
    profile a = profile b := by
  have h' : a ∈ connectedComponent b := ConnectedComponents.coe_eq_coe'.1 h
  exact Prod.ext (tags_eq h).1 (counts_constant.apply_eq_of_isPreconnected
    isPreconnected_connectedComponent h' mem_connectedComponent)

theorem profile_lower (n : ℕ) (rows : Fin n → Profile)
    (hd : Function.Injective rows)
    (he : ∀ i, ∃ f ∈ U, profile f = rows i) : (n:Cardinal) ≤ B2 := by
  choose f hm hp using he
  let R : Fin n → ConnectedComponents U := fun i => ConnectedComponents.mk ⟨f i,hm i⟩
  have h : Function.Injective R := by
    intro a b hab
    apply hd
    rw [← hp a, ← hp b]
    exact profile_eq (a:=⟨f a,hm a⟩) (b:=⟨f b,hm b⟩) hab
  unfold B2
  simpa using Cardinal.mk_le_of_injective h

instance : LocallyPathConnectedSpace (↥U) := open_U.locallyPathConnectedSpace

theorem coefficient_paths (f g : ↥U) :
    Joined f g ↔ ConnectedComponents.mk f = ConnectedComponents.mk g :=
  joined_iff_component f g

end Chambers
