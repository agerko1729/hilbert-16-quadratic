import Expansion261
import Lower261

/-! Lower estimates retained by the decomposition. At an occupied
source both the leading class and the marked count are invariants. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Affine
variable {s : ℝ} {Q : ℕ∞ × ℕ∞ → Prop}

theorem empty_profile_lower (n : ℕ) (r : Fin n → Profile) (hi : Injective r)
    (he : ∀ i, ∃ f ∈ emptySubset, profile f = r i) : (n : Cardinal) ≤ countEmpty := by
  choose f hf hrow using he
  let v : Fin n → emptySubset := fun i => ⟨f i,hf i⟩
  have hinj : Injective (fun i => ConnectedComponents.mk (v i)) := by
    intro i j h
    have h' := congrArg emptyMap_cont.connectedComponentsMap h
    change emptyMap_cont.connectedComponentsMap (ConnectedComponents.mk (v i)) =
      emptyMap_cont.connectedComponentsMap (ConnectedComponents.mk (v j)) at h'
    rw [Continuous.connectedComponentsMap_mk,Continuous.connectedComponentsMap_mk] at h'
    have he := profile_eq h'
    change profile (f i) = profile (f j) at he
    exact hi ((hrow i).symm.trans (he.trans (hrow j)))
  simpa [countEmpty] using Cardinal.mk_le_of_injective hinj

theorem gradient_empty {v : Space → ℝ} {f : Coeff} (h₁ : ¬badFinite f) (h₂ : ¬badInfinity f)
    (cv : ContinuousOn v disk) (hv : Lyap.Gradient f v) : f ∈ emptySubset := by
  refine ⟨Lyap.mem_of_gradient h₁ h₂ cv hv,?_⟩
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro G hG
  obtain ⟨z,T,hz,_⟩ := Lift.of_periodic hG.1
  have hm := (Lyap.gradient_robust (Lyap.jac_ne_zero h₁ h₂) cv hv).self_of_nhds.2 z hz.toTrajectory
  have he := hm hz.pos
  have h : z T = z 0 := by simpa using hz.periodic 0
  simp [h] at he

open Potential in
theorem empty_fifteen : 15 ≤ countEmpty := by
  have row {a h k e : ℝ} {q : Profile}
      (cert : ¬badFinite (axial a h k e) ∧ ¬badInfinity (axial a h k e) ∧
        profile (axial a h k e) = q) : ∃ f ∈ emptySubset, profile f = q :=
    ⟨axial a h k e,gradient_empty cert.1 cert.2.1 (continuous_value _ _ _ _ _ _ _).continuousOn
      (gradient _ _ _ _ _ _ _),cert.2.2⟩
  apply empty_profile_lower 15 rows distinct_rows
  intro i
  fin_cases i
  · exact row sample0010
  · exact row sample0030
  · exact row sample0230
  · exact row sample1110
  · exact row sample1111
  · exact row sample1130
  · exact row sample1131
  · exact row sample1330
  · exact row sample1331
  · exact row sample2011
  · exact row sample2031
  · exact row sample2211
  · exact row sample2231
  · exact row sample3131
  · exact row sample3132

theorem oriented_leading (f : Coeff) (b : Bool × Bool) : leadingTag (orient b f) = leadingTag f := by
  have hr : leadResultant (orient b f) = leadResultant f := by
    rcases b with ⟨(_|_),(_|_)⟩ <;> simp [leadResultant,orient,reflect,Binary.resultant] <;> ring
  let A := fun g : Coeff => Binary.orient (g 3) (g 4) (g 5) (g 9) (g 10) (g 11)
  have ha : A (orient b f) = A f := by
    rcases b with ⟨(_|_),(_|_)⟩ <;> simp [A,orient,reflect,Binary.orient] <;> ring
  have he (g : Coeff) : leadingTag g =
      if leadResultant g < 0 then if A g < 0 then -2 else 2 else 0 := rfl
  rw [he,he,hr,ha]

def signature (y : sourceFields s Q) := (leadingTag y,sizes y 0)

theorem signature_constant : IsLocallyConstant (signature (s := s) (Q := Q)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro y
  let g : sourceFields s Q → U := fun x => ⟨x.val,x.2.1⟩
  have hg : Continuous g := continuous_subtype_val.subtype_mk _
  have ht := (IsLocallyConstant.iff_eventually_eq _).1 leadingTag_locallyConstant (g y)
  have hz := Capture.mark_constant y.2.1 y.2.2.2.1.1
  have hf : Continuous (fun x : sourceFields s Q => (x.val,(0:Plane))) :=
    continuous_subtype_val.prodMk continuous_const
  filter_upwards [(hg.tendsto y).eventually ht, (hf.tendsto y).eventually hz] with x hx h'
  exact Prod.ext hx (h' x.2.2.2.1.1)

theorem source_signature {f : Coeff} {p : Plane} (hf : f ∈ U) (hp : occupied f p)
    (hs : sigma f = s) (hQ : Q (sizes f p)) :
    ∃ y : sourceFields s Q, signature y = (leadingTag f,sizes f p) := by
  obtain ⟨b,q,ht,hc,he⟩ := orient_source hf hp
  obtain ⟨r,hr,he'⟩ := suitable_of_oriented hp ht hc he
  let y : sourceFields s Q := ⟨_,hr.value_mem hf hs (he'.symm ▸ hQ)⟩
  have h : JoinedIn U (orient b f) y := center_joined ((orient_regular b _).2 hf) hr.time
  have ht : leadingTag (orient b f) = leadingTag y := (tags_eq (mk_eq_of_joined h.joined_subtype)).2
  have he : sizes y 0 = sizes f p :=
    (sizes_center hr.time).symm.trans ((sizes_orient b _ _).trans he')
  exact ⟨y,Prod.ext (ht.symm.trans (oriented_leading f b)) he⟩

theorem source_lower (n : ℕ) (r : Fin n → ℤ × ℕ∞ × ℕ∞) (hi : Injective r)
    (he : ∀ i, ∃ y : sourceFields s Q, signature y = r i) :
    (n : Cardinal) ≤ Cardinal.mk (CenteredComponents s Q) := by
  choose y hrow using he
  have h : Injective (fun i => ConnectedComponents.mk (y i)) := by
    intro i j h
    apply hi
    rw [←hrow i,←hrow j]
    exact signature_constant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      (ConnectedComponents.coe_eq_coe'.mp h) mem_connectedComponent
  simpa only [Cardinal.mk_fin] using Cardinal.mk_le_of_injective h

end Chambers.Affine
