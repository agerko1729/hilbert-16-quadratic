import Symmetry261
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Connected.TotallyDisconnected

/-! Changes of orthogonal frame on the compactification. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers

variable {f g : Coeff} {z : ℝ → Space} {T : ℝ}

/-- A linear change of hemisphere coordinates intertwining the
compactified fields. The identity is required in ambient space to
enable direct differentiation. -/
structure Frame (f g : Coeff) (A : Space →L[ℝ] Space) : Prop where
  inj : Injective A
  hemis : MapsTo A disk disk
  dots : ∀ z v, dot (A z) (A v) = dot z v
  vector : ∀ z, compact g (A z) = A (compact f z)
  saddles : ∀ z, saddle f z → saddle g (A z)

namespace Frame
variable {A : Space →L[ℝ] Space} (H : Frame f g A)
include H

theorem variation (p v : Space) :
    fderiv ℝ (compact g) (A p) (A v) = A (fderiv ℝ (compact f) p v) := by
  have he : compact g ∘ A = A ∘ compact f := funext H.vector
  have hg := ((diff_compact_all g (A p)).hasFDerivAt.comp p A.hasFDerivAt).fderiv
  have hf := (A.hasFDerivAt.comp p (diff_compact_all f p).hasFDerivAt).fderiv
  rw [he,hf] at hg
  exact congrArg (fun L : Space →L[ℝ] Space => L v) hg.symm

theorem motion (h : Trajectory f z) : Trajectory g (A ∘ z) where
  mem t := H.hemis (h.mem t)
  ode t := by
    change HasDerivAt _ (compact g (A (z t))) _
    rw [H.vector]
    exact A.hasFDerivAt.comp_hasDerivAt t (h.ode t)
  moving t := by
    simp only [Function.comp_apply,H.vector]
    intro he
    exact h.moving t (H.inj (he.trans (map_zero A).symm))

theorem orbit (h : ClosedOrbit f z T) : ClosedOrbit g (A ∘ z) T where
  toTrajectory := H.motion h.toTrajectory
  pos := h.pos
  periodic t := congrArg A (h.periodic t)
  simple _ hs _ ht he := h.simple hs ht (H.inj he)

theorem carry_neutral : neutral f → neutral g := by
  rintro ⟨z,T,hz,v,hv,ht,hi,b,hb⟩
  refine ⟨A ∘ z,T,H.orbit hz,A ∘ v,?_,?_,?_, b,?_⟩
  · intro t
    simp only [Function.comp_apply,H.variation]
    exact A.hasFDerivAt.comp_hasDerivAt t (hv t)
  · intro t
    simp only [Function.comp_apply,H.dots,ht]
  · intro c hc
    exact hi c (H.inj (by simpa only [Function.comp_apply,H.vector,map_smul] using hc))
  · simp only [Function.comp_apply,H.vector,hb,map_add,map_smul]

theorem carry_edge {p q : Space} (h : edge f p q) : edge g (A p) (A q) := by
  obtain ⟨hp,hq,z,hz,hzp,hzq⟩ := h
  exact ⟨H.saddles p hp, H.saddles q hq, A ∘ z, H.motion hz,
    (A.continuous.tendsto p).comp hzp, (A.continuous.tendsto q).comp hzq⟩

theorem carry_circuit : circuit f → circuit g := by
  rintro ⟨a,ha⟩
  exact ⟨A a, Relation.TransGen.lift A (fun _ _ h => H.carry_edge h) _ _ ha⟩

end Frame

def reflect (f : Coeff) : Coeff :=
  ![f 0,f 1,-f 2,f 3,-f 4,f 5,-f 6,-f 7,f 8,-f 9,f 10,-f 11]

def flipY (p : Plane) : Plane := (p.1,-p.2)

def mirror : Space →L[ℝ] Space where
  toFun z := (flipY z.1,z.2)
  map_add' x y := by ext <;> simp [flipY,add_comm]
  map_smul' c z := by ext <;> simp [flipY]
  cont := by unfold flipY; fun_prop

theorem reflect_twice (f : Coeff) : reflect (reflect f) = f := by
  funext i
  fin_cases i <;> simp [reflect]

theorem reflect_neg (f : Coeff) : reflect (-f) = -reflect f := by
  funext i
  fin_cases i <;> simp [reflect]

theorem reflect_cont : Continuous reflect := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [reflect] <;> fun_prop

theorem flipY_twice (p : Plane) : flipY (flipY p) = p := by simp [flipY]
theorem flipY_zero : flipY 0 = 0 := by ext <;> simp [flipY]
theorem mirror_apply (z : Space) : mirror z = (flipY z.1,z.2) := rfl
theorem mirror_twice (z : Space) : mirror (mirror z) = z := by
  simp [mirror_apply,flipY_twice]

theorem reflect_hom (f : Coeff) (p : Plane) (w : ℝ) :
    hom (reflect f) (flipY p) w = flipY (hom f p w) := by
  ext <;> simp [reflect,flipY,hom]
  ring

theorem reflect_tr (f : Coeff) (p : Plane) : tr (reflect f) (flipY p) = tr f p := by
  simp [tr,reflect,flipY]

theorem reflect_det (f : Coeff) (p : Plane) : det (reflect f) (flipY p) = det f p := by
  simp [det,reflect,flipY]
  ring

theorem reflect_ang (f : Coeff) (p : Plane) : ang (reflect f) (flipY p) = - ang f p := by
  rw [ang,reflect_hom]
  simp [ang,flipY]
  ring

theorem reflect_turn (f : Coeff) (p : Plane) : turn (reflect f) (flipY p) = turn f p := by
  simp [turn,reflect,flipY]
  ring

theorem reflect_radial (f : Coeff) (z : Space) :
    radial (reflect f) (mirror z) = radial f z := by
  simp only [radial,mirror_apply,reflect_hom]
  simp [flipY]

theorem reflect_affine (z : Space) : affine (mirror z) = flipY (affine z) := by
  simp [affine,mirror_apply,flipY,neg_div]

theorem reflect_compact (f : Coeff) (z : Space) :
    compact (reflect f) (mirror z) = mirror (compact f z) := by
  rw [compact,reflect_radial,mirror_apply,mirror_apply]
  simp only [reflect_hom,compact]
  ext <;> simp [flipY]
  ring

theorem mirror_disk : MapsTo mirror disk disk := by
  intro z hz
  simpa [disk,mirror_apply,flipY] using hz

theorem reflect_frame (f : Coeff) : Frame f (reflect f) mirror where
  inj := Function.Involutive.injective mirror_twice
  hemis := mirror_disk
  dots z v := by simp [mirror_apply,flipY,dot]
  vector := reflect_compact f
  saddles z h := by
    obtain ⟨hm,hz,h⟩ := h
    refine ⟨mirror_disk hm, by rw [reflect_compact,hz,map_zero], ?_⟩
    rcases h with ⟨hw,hd⟩ | ⟨hw,hd⟩
    · left
      refine ⟨hw,?_⟩
      rwa [reflect_affine,reflect_det]
    · right
      refine ⟨hw,?_⟩
      rwa [reflect_radial,mirror_apply,reflect_turn]

theorem reflect_events : MapsTo reflect events events := by
  intro f h
  rcases h with ⟨p,hp,he⟩ | ⟨p,hp,ha,he⟩ | h | h
  · left
    refine ⟨flipY p,?_,?_⟩
    · show hom (reflect f) (flipY p) 1 = _
      rw [reflect_hom,show hom f p 1 = 0 from hp,flipY_zero]
    · rwa [reflect_tr,reflect_det]
  · right; left
    have hy : flipY p ≠ 0 := by
      intro hc
      exact hp (by rw [← flipY_twice p,hc,flipY_zero])
    refine ⟨flipY p,hy,by rw [reflect_ang,ha,neg_zero],?_⟩
    rcases he with he | he
    · exact Or.inl (by rw [reflect_hom,he,flipY_zero])
    · exact Or.inr (by rw [reflect_turn,he])
  · exact Or.inr (Or.inr (Or.inl ((reflect_frame f).carry_neutral h)))
  · exact Or.inr (Or.inr (Or.inr ((reflect_frame f).carry_circuit h)))

theorem reflect_discriminant (f : Coeff) : reflect f ∈ discriminant ↔ f ∈ discriminant := by
  have h := maps_discriminant reflect_cont reflect_events
  exact ⟨fun h' => by simpa only [reflect_twice] using h h', fun h' => h h'⟩

theorem reflect_U (f : Coeff) : reflect f ∈ U ↔ f ∈ U :=
  not_congr (reflect_discriminant f)

def reversed (f : U) : U := ⟨-f.val,(neg_U f.val).2 f.property⟩

def reflected (f : U) : U := ⟨reflect f.val,(reflect_U f.val).2 f.property⟩

theorem reversed_cont : Continuous reversed :=
  continuous_subtype_val.neg.subtype_mk _

theorem reflected_cont : Continuous reflected :=
  (reflect_cont.comp continuous_subtype_val).subtype_mk _

def reverseComponent : ConnectedComponents U → ConnectedComponents U :=
  reversed_cont.connectedComponentsMap
def reflectComponent : ConnectedComponents U → ConnectedComponents U :=
  reflected_cont.connectedComponentsMap

theorem reverseComponent_mk (f : U) :
    reverseComponent (ConnectedComponents.mk f) = ConnectedComponents.mk (reversed f) :=
  reversed_cont.connectedComponentsMap_mk _

theorem reflectComponent_mk (f : U) :
    reflectComponent (ConnectedComponents.mk f) = ConnectedComponents.mk (reflected f) :=
  reflected_cont.connectedComponentsMap_mk _

theorem reverseComponent_twice : Involutive reverseComponent := by
  intro c
  obtain ⟨f,rfl⟩ := ConnectedComponents.surjective_coe c
  rw [reverseComponent_mk,reverseComponent_mk]
  exact congrArg ConnectedComponents.mk (Subtype.ext (neg_neg f.val))

theorem reflectComponent_twice : Involutive reflectComponent := by
  intro c
  obtain ⟨f,rfl⟩ := ConnectedComponents.surjective_coe c
  rw [reflectComponent_mk,reflectComponent_mk]
  exact congrArg ConnectedComponents.mk (Subtype.ext (reflect_twice f.val))

theorem components_commute : Function.Commute reflectComponent reverseComponent := by
  intro c
  obtain ⟨f,rfl⟩ := ConnectedComponents.surjective_coe c
  rw [reverseComponent_mk,reflectComponent_mk,reflectComponent_mk,reverseComponent_mk]
  exact congrArg ConnectedComponents.mk (Subtype.ext (reflect_neg f.val))

end Chambers
