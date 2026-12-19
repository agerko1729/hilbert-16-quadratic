import InletStart261

/-! Propagation over a connected family of rotation
intervals. No choice of continuous lift of the parameter
is necessary: locally the same parameter works. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet.Route
open Node.Elliptic

def Works (L : Route) := ∃ t, L.Ok t
def Chooses (L : Route) (f : Coeff) := ∃ t, L.Ok t ∧ Related f (L.F t)

variable {L : Route} {t : ℝ} {f g : Coeff}
theorem Chooses.branch (h : L.Chooses f) (ht : L.Ok t) : Related f (L.F t) := by
  obtain ⟨u,hu,hf⟩ := h
  exact hu.same ht hf

theorem Works.chooses (h : L.Works) : ∃ f, L.Chooses f := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨f,hf⟩ := Double.germ ht.double
  exact ⟨f,t,ht,hf⟩

theorem Chooses.prepend (h : L.Chooses g) (hj : JoinedIn U f g) : L.Chooses f := by
  obtain ⟨t,ht,hh⟩ := h
  exact ⟨t,ht,hh.prepend hj⟩

theorem Chooses.unique (h : L.Chooses f) (k : L.Chooses g) : JoinedIn U f g := by
  obtain ⟨t,ht,hf⟩ := h
  exact hf.unique (k.branch ht) (Double.active ht.double)

theorem Ok.chosen (h : L.Ok t) (hf : L.F t∈U) : L.Chooses (L.F t) := by
  obtain ⟨g,hg⟩ := Double.germ h.double
  have he := hg.self_of_nhds ⟨h.double.rotor.base,h.double.trace⟩ hf
  exact ⟨t,h,hg.prepend he.symm⟩

variable {X : Type*} [TopologicalSpace X] {φ : X → Route} {x y : X}

def Varies (φ : X → Route) :=
  ∀ x t, t∈(φ x).interval → (∀ᶠ y in 𝓝 x, t∈(φ y).interval) ∧ ContinuousAt (fun y => (φ y).F t) x

theorem Chooses.near (h : (φ x).Chooses f) (hc : Varies φ) :
    ∀ᶠ y in 𝓝 x, (φ y).Chooses f := by
  obtain ⟨t,ht,hf⟩ := h
  obtain ⟨hh,ha⟩ := hc _ _ ht.valid
  filter_upwards [hh,ha.eventually hf.near,ha.eventually ht.double.near] with y hy hg hd
  exact ⟨t,ok_of_bands hy (hd ((φ y).rotor _ hy).base),hg⟩

theorem Chooses.transfer (h : (φ x).Chooses f) (hc : Varies φ) {W : Set X}
    (hw : IsPreconnected W) (hh : ∀ x∈W, (φ x).Works) (hx : x∈W) (hy : y∈W) :
    (φ y).Chooses f := by
  let : PreconnectedSpace W := Subtype.preconnectedSpace hw
  let a := fun x : W => (φ x).Chooses f
  have he : IsLocallyConstant a := by
    apply (IsLocallyConstant.iff_eventually_eq a).mpr
    intro x
    obtain ⟨b,hb⟩ := (hh x x.2).chooses
    filter_upwards [(continuous_subtype_val.tendsto x).eventually (hb.near hc)] with y hy
    exact propext ⟨fun hh => hb.prepend (hh.unique hy),fun hh => hy.prepend (hh.unique hb)⟩
  exact (he.apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨y,hy⟩).mp h

end Chambers.Sct.Inlet.Route
