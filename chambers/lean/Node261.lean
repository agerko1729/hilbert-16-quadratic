import SaddlePath261
import Profiles261

/-!
# One real source node and only saddles elsewhere

The inequalities allow a repeated nonzero eigenvalue. The algebraic
locus is defined independently of any orbit assumptions.
-/
open Set Function
noncomputable section
namespace Chambers.Node
open Chambers.Affine

def Nodal (A : Matrix2) : Prop :=
  0 < determinant A ∧ 0 < trace A ∧ 4*determinant A ≤ (trace A)^2

def At (f : Coeff) (p : Plane) : Prop :=
  vel f p = 0 ∧ 0 < det f p ∧ 0 < tr f p ∧ 4*det f p ≤ (tr f p)^2 ∧
    ∀ q, vel f q = 0 → q ≠ p → det f q < 0

def Locus (t : ℤ) (n : ℕ) : Set Coeff :=
  {f | ¬ badInfinity f ∧ leadingTag f = t ∧ angularTag f = n ∧ ∃ p, At f p}

theorem At.nodal {f : Coeff} {p : Plane} (h : At f p) : Nodal (jac f p) := by
  rw [Nodal,determinant_jac,trace_jac]
  exact ⟨h.2.1,h.2.2.1,h.2.2.2.1⟩

theorem At.goodFinite {f : Coeff} {p : Plane} (h : At f p) : ¬ badFinite f := by
  rintro ⟨q,hq,hh⟩
  by_cases he : q = p
  · subst q
    exact hh.elim h.2.1.ne' fun h' => h.2.2.1.ne' h'.2
  · have hd := h.2.2.2.2 q hq he
    exact hh.elim hd.ne fun h' => hd.not_gt h'.1

theorem At.simple {f : Coeff} {p : Plane} (h : At f p) : SimpleZeros f :=
  fun q hq hz => h.goodFinite ⟨q,hq,Or.inl hz⟩

theorem At.saddles {f : Coeff} {p : Plane} (h : At f p) :
    Zeros.saddles f = zeros f \ {p} := by
  ext q
  change (vel f q = 0 ∧ det f q < 0) ↔ (vel f q = 0 ∧ q ≠ p)
  exact ⟨fun hx => ⟨hx.1,fun he => hx.2.not_gt (he.symm ▸ h.2.1)⟩,
    fun hx => ⟨hx.1,h.2.2.2.2 q hx.1 hx.2⟩⟩

theorem At.count {f : Coeff} {p : Plane} (h : At f p) (hl : LeadingRegular f) :
    ((Zeros.saddles f).ncard:ℤ) = 1-leadingTag f := by
  obtain ⟨_,hi⟩ := Zeros.index_sum hl h.simple
  have he : (zeros f).ncard = (Zeros.saddles f).ncard + 1 := by
    have he : zeros f = insert p (Zeros.saddles f) := by
      rw [h.saddles]
      ext q
      have hp : p ∈ zeros f := h.1
      simp only [mem_insert_iff,mem_sdiff,mem_singleton_iff]
      grind
    have hs : (Zeros.saddles f).Finite :=
      (Zeros.finite hl h.simple).subset (fun _ hh => hh.1)
    have hb : p ∉ Zeros.saddles f := fun hp => hp.2.not_gt h.2.1
    rw [he,ncard_insert_of_notMem hb hs]
  omega

theorem At.push {M : Matrix2} {u p : Plane} {f g : Coeff}
    (h : At f p) (hp : Pushes M u f g) : At g (act M p + u) := by
  unfold At
  rw [hp.forward,h.1,act_zero,(hp.eigenvalues p).1,(hp.eigenvalues p).2]
  refine ⟨rfl,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
  intro q hq hn
  let z := act (inv M) (q-u)
  have he : act M z + u = q := by unfold z; rw [act_inv _ _ hp.nonsingular,sub_add_cancel]
  have hz : vel f z = 0 := by
    by_contra hh
    exact hp.act_ne hh (by rw [←hp.forward,he,hq])
  have hzp : z ≠ p := by intro hz'; rw [hz'] at he; exact hn he.symm
  rw [←he,(hp.eigenvalues z).2]
  exact h.2.2.2.2 z hz hzp

def infinitySet : Set Coeff := {f | ¬badInfinity f}

private theorem coord (i : Fin 12) : Continuous (fun z : ↥infinitySet => z.val i) :=
  (continuous_apply i).comp continuous_subtype_val

theorem leading_const : IsLocallyConstant (fun z : ↥infinitySet => leadingTag z.val) := by
  unfold leadingTag
  exact Binary.leadingClass_locallyConstant (coord 3) (coord 4) (coord 5)
    (coord 9) (coord 10) (coord 11)
    (fun z => (leading_criterion _).mp ((infinity_regular_iff _).mp z.2).1)

theorem angular_const : IsLocallyConstant (fun z : ↥infinitySet => angularTag z.val) := by
  unfold angularTag
  exact Binary.angularClass_locallyConstant (coord 9) ((coord 10).sub (coord 3))
    ((coord 11).sub (coord 4)) (coord 5).neg (fun z => ((infinity_regular_iff _).mp z.2).2)

theorem infinity_tags {f g : Coeff} (h : JoinedIn infinitySet f g) :
    leadingTag f = leadingTag g ∧ angularTag f = angularTag g := by
  let : LocallyPathConnectedSpace (↥infinitySet) := open_infinity.locallyPathConnectedSpace
  have he := (joined_iff_component _ _).mp h.joined_subtype
  have hm := ConnectedComponents.coe_eq_coe'.mp he
  have h₁ := leading_const.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    hm mem_connectedComponent
  have h₂ := angular_const.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    hm mem_connectedComponent
  exact ⟨h₁,h₂⟩

private def frames : Set (Matrix2 × Plane) := directMatrices ×ˢ univ
private def orbit (f : Coeff) (p : Matrix2 × Plane) := change p.1 p.2 f

private theorem frames_joined {M : Matrix2} (hM : 0 < determinant M) (u : Plane) :
    JoinedIn frames (Id2,0) (M,u) := by
  have hu : JoinedIn (univ : Set Plane) 0 u := by
    let L : ℝ → Plane := fun t => t • u
    have hl : Continuous L := by unfold L; fun_prop
    exact JoinedIn.ofLine hl.continuousOn (by simp [L]) (by simp [L]) (subset_univ _)
  exact (join_matrix hM).prod hu

private theorem cont_orbit (f : Coeff) : ContinuousOn (orbit f) frames := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact change_cont continuous_subtype_val.fst continuous_subtype_val.snd continuous_const
    (fun p : frames => ne_of_gt p.2.1)

theorem joined_change {f : Coeff} {t : ℤ} {n : ℕ} (hf : f ∈ Locus t n)
    {M : Matrix2} (hM : 0 < determinant M) (u : Plane) :
    JoinedIn (Locus t n) f (change M u f) := by
  have hi : orbit f '' frames ⊆ infinitySet := by
    rintro _ ⟨w,hw,rfl⟩ hb
    exact hf.1 ((change_spec _ _ _ (ne_of_gt hw.1)).inverse.infinity hb)
  have hs : orbit f '' frames ⊆ Locus t n := by
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨p,hp⟩ := hf.2.2.2
    have hj := ((frames_joined hw.1 w.2).map (cont_orbit f)).mono hi
    have he := infinity_tags hj
    simp only [orbit,change_id] at he
    exact ⟨hi ⟨w,hw,rfl⟩,he.1.symm.trans hf.2.1,he.2.symm.trans hf.2.2.1,
      _,hp.push (change_spec _ _ _ (ne_of_gt hw.1))⟩
  have hj := ((frames_joined hM u).map (cont_orbit f)).mono hs
  simpa only [orbit,change_id] using hj

theorem join_origin {f : Coeff} {t : ℤ} {n : ℕ} (hf : f ∈ Locus t n) :
    ∃ g : Coeff, At g 0 ∧ JoinedIn (Locus t n) f g := by
  obtain ⟨p,hp⟩ := hf.2.2.2
  have hd : 0 < determinant Id2 := by norm_num [determinant,Id2,wedge]
  have h := hp.push (change_spec Id2 (-p) f hd.ne')
  rw [act_id,add_neg_cancel] at h
  exact ⟨_,h,joined_change hf hd _⟩

end Chambers.Node
