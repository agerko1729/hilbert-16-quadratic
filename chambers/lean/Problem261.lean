import Field261
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Connected.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-! The statement is independent of the enumeration and of FourCycles.
All dynamics are on the closed northern hemisphere of the Poincaré sphere.
The affine chart is (x/w,y/w). The boundary equation in angle θ is
θ' = ang f (cos θ,sin θ). The two eigenvalues at a boundary zero
are turn and -radial. Either representative of a projective direction
can be used to test for a zero eigenvalue. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers

def badFinite (f : Coeff) : Prop :=
  ∃ p, vel f p = 0 ∧ (det f p = 0 ∨ (0 < det f p ∧ tr f p = 0))

def badInfinity (f : Coeff) : Prop :=
  ∃ p : Plane, p ≠ 0 ∧ ang f p = 0 ∧ (hom f p 0 = 0 ∨ turn f p = 0)

def affine (z : Space) : Plane := (z.1.1 / z.2, z.1.2 / z.2)

def saddle (f : Coeff) (z : Space) : Prop :=
  z ∈ disk ∧ compact f z = 0 ∧
    ((0 < z.2 ∧ det f (affine z) < 0) ∨ (z.2 = 0 ∧ 0 < turn f z.1 * radial f z))

structure Trajectory (f : Coeff) (z : ℝ → Space) : Prop where
  mem : ∀ t, z t ∈ disk
  ode : ∀ t, HasDerivAt z (compact f (z t)) t
  moving : ∀ t, compact f (z t) ≠ 0

/-- One traversal. No choice of a return function outside its domain. -/
structure ClosedOrbit (f : Coeff) (z : ℝ → Space) (T : ℝ) : Prop extends Trajectory f z where
  pos : 0 < T
  periodic : Function.Periodic z T
  simple : InjOn z (Ico 0 T)

/-- The transverse multiplier is one when the linearized transport
fixes a nonzero tangent class modulo the flow direction. -/
def neutral (f : Coeff) : Prop :=
  ∃ (z : ℝ → Space) (T : ℝ), ClosedOrbit f z T ∧
    ∃ v : ℝ → Space,
      (∀ t, HasDerivAt v (fderiv ℝ (compact f) (z t) (v t)) t) ∧
      (∀ t, dot (z t) (v t) = 0) ∧
      (∀ c : ℝ, v 0 ≠ c • compact f (z 0)) ∧
      ∃ c : ℝ, v T = v 0 + c • compact f (z 0)

def edge (f : Coeff) (a b : Space) : Prop :=
  saddle f a ∧ saddle f b ∧ ∃ z : ℝ → Space, Trajectory f z ∧
    Tendsto z atBot (𝓝 a) ∧ Tendsto z atTop (𝓝 b)

/-- The transitive closure requires at least one edge. -/
def circuit (f : Coeff) : Prop := ∃ a, Relation.TransGen (edge f) a a

def events : Set Coeff := {f | badFinite f ∨ badInfinity f ∨ neutral f ∨ circuit f}
def discriminant : Set Coeff := closure events
def U : Set Coeff := discriminantᶜ

def B2 : Cardinal := Cardinal.mk (ConnectedComponents U)

/-- Research target, defined without a finiteness assumption. -/
def ExactCount : Prop := B2 = 261

theorem open_U : IsOpen U := isClosed_closure.isOpen_compl

theorem no_event {f : Coeff} (hf : f ∈ U) : f ∉ events :=
  fun h => hf (subset_closure h)

theorem simple_of_mem {f : Coeff} (hf : f ∈ U) : SimpleZeros f :=
  fun p hp hd => no_event hf (Or.inl ⟨p, hp, Or.inl hd⟩)

theorem regular_of_mem {f : Coeff} (hf : f ∈ U) : LeadingRegular f := by
  intro p hp hh
  have ha : ang f p = 0 := by simp [ang, hh]
  exact no_event hf (Or.inr (Or.inl ⟨p,hp,ha,Or.inl hh⟩))

theorem trace_ne_zero {f : Coeff} (hf : f ∈ U) (p : Plane)
    (he : vel f p = 0) (hd : 0 < det f p) : tr f p ≠ 0 :=
  fun h => no_event hf (Or.inl ⟨p,he,Or.inr ⟨hd,h⟩⟩)

theorem no_repeated_direction {f : Coeff} (hf : f ∈ U) {p : Plane}
    (hp : p ≠ 0) (ha : ang f p = 0) : turn f p ≠ 0 :=
  fun h => no_event hf (Or.inr (Or.inl ⟨p,hp,ha,Or.inr h⟩))

theorem genuine_quadratic {f : Coeff} (hf : f ∈ U) : f 3 ≠ 0 ∨ f 9 ≠ 0 := by
  by_cases h : f 3 = 0
  · right
    intro g
    have hm := regular_of_mem hf (1,0) (by simp)
    exact hm (by simp [hom,h,g])
  · exact Or.inl h

end Chambers
