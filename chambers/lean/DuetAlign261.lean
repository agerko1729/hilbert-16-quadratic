import DuetTurn261
import CapMulti261

/-! Every empty field with one real angular direction and
oppositely stable marks reaches an invariant secant. -/
open Set
noncomputable section
namespace Chambers.Duet
open Chambers.Affine Wheel
variable {f g : Coeff} {a b t : ℝ} {p q : Plane}

theorem Pair.hand (h : Pair g L R) (hp : vel g p = 0) (hf : Node.Focus (jac g p)) :
    0 < handed g p*g 6 := by
  have hh := left_ne_zero_of_mul hf.offdiag.ne
  have hL : (jac g L).1.2 = 2*g 6 := by simp [jac,L,h.coeffs.2.1,h.coeffs.2.2.2]
  have hR : (jac g R).1.2 = -(2*g 6) := by simp [jac,R,h.coeffs.2.1,h.coeffs.2.2.2]
  unfold handed
  rcases h.positive hp (focus_index hf).le with rfl|rfl
  · rw [hL] at hh ⊢
    have hn := right_ne_zero_of_mul hh
    nlinarith only [mul_pos h.source.2.2 (sq_pos_of_ne_zero hn)]
  rw [hR] at hh ⊢
  have hn := right_ne_zero_of_mul (neg_ne_zero.mp hh)
  nlinarith only [mul_pos (neg_pos.mpr h.sink.2.2) (sq_pos_of_ne_zero hn)]

theorem Pair.ordered (h : Pair f L R) (h' : Pair g L R)
    (hp : vel g p = 0) (hf : Node.Focus (jac g p)) (hs : StrictAt f g p) :
    OrderedFocus f g p := by
  have hw (q : Plane) : 0 ≤ handed g p*wedge (vel g q) (vel f q) := by
    by_cases hv : vel g q = 0
    · simp [hv,wedge]
    exact (hs q 1 hv).le
  rcases h'.positive hp (focus_index hf).le with rfl|rfl
  · exact ⟨h.source.2.1,mul_pos h.source.2.2 h'.source.2.2,hw⟩
  exact ⟨h.sink.2.1,mul_pos_of_neg_of_neg h.sink.2.2 h'.sink.2.2,hw⟩

theorem Pair.strict (h : Pair (shift f a b t) L R) (ht : t ∈ Ioc 0 1)
    (hd : b^2 < 4*a) (hp : vel (shift f a b t) p = 0) (hf : Node.Focus (jac (shift f a b t) p)) :
    StrictAt f (shift f a b t) p := by
  have hu := h.hand hp hf
  rw [show shift f a b t 6 = (1-t)*f 6 from congrArg Prod.snd (center f a b t),mul_left_comm] at hu
  have hv := pos_of_mul_pos_right hu (sub_nonneg.mpr ht.2)
  intro q w hw
  have he := SaddleForm.left_spec f (matrix f a b t) q w
  change hom (shift f a b t) q w = _ at he
  have hn : hom f q w ≠ 0 := by intro h'; rw [he,h',act_zero] at hw; exact hw rfl
  rw [he,sign]
  nlinarith only [mul_pos (mul_pos hv ht.1) (Node.Q_pos hd hn)]

theorem Pair.align (h : Pair f L R) (hu : f ∈ U) (hn : NoOrbit f) (ha : angularTag f = 1) :
    ∃ g, JoinedIn U f g ∧ Pair g L R ∧ g 6 = 0 := by
  by_cases hz : f 6 = 0
  · exact ⟨f,JoinedIn.refl hu,h,hz⟩
  have hi : ¬badInfinity f := fun he => no_event hu (.inr (.inl he))
  obtain ⟨hl,hd⟩ := (infinity_regular_iff f).mp hi
  have hd' : delta f < 0 := by
    rcases lt_or_gt_of_ne hd with hd|hd
    · exact hd
    have h' : angularTag f = 3 := ite_eq_left hd
    omega
  obtain ⟨a,b,hd,hf⟩ := Node.has_Q hd'
  have hj : JoinedIn U f (shift f a b 1) := by
    apply JoinedIn.ofLine (cont f a b).continuousOn (start _ _ _) rfl
    rintro _ ⟨t,ht,rfl⟩
    rcases ht.1.eq_or_lt with h₀|h₀
    · rw [←h₀,start]; exact hu
    obtain ⟨hb,hc⟩ := roots (t:=t) hf hd hl hz
    have h' := h.shifted hd hz ht
    have hs (p : Plane) := h'.strict (p:=p) ⟨h₀,ht.2⟩ hd
    have he : Compare f (shift f a b t) := ⟨hu,hn,Node.left_zeros (det_pos hd hz).ne' f,
      h'.finite,hb,fun p hp hx => h.ordered h' hp hx (hs p hp hx)⟩
    exact he.one_direction ha hc hs
  exact ⟨_,hj,h.shifted hd hz (by simp),by simpa using congrArg Prod.snd (center f a b 1)⟩

theorem Pair.reduce (h : Pair f p q) (hu : f ∈ U) (hn : NoOrbit f) (ha : angularTag f = 1) :
    ∃ g, JoinedIn U f g ∧ Pair g L R ∧ g 6 = 0 ∧ angularTag g = 1 := by
  obtain ⟨g,hj,hg⟩ := h.normalize hu
  have he : ConnectedComponents.mk (⟨f,hu⟩ : U) = ConnectedComponents.mk (⟨g,hj.target_mem⟩ : U) :=
    Node.component_of_joined hj
  have ha' : angularTag g = 1 := (congrArg (fun r => r.1) (profile_eq he)).symm.trans ha
  obtain ⟨k,hk,hp,hz⟩ := hg.align hj.target_mem ((noOrbit_eq he).mp hn) ha'
  have he' : ConnectedComponents.mk (⟨g,hj.target_mem⟩ : U) = ConnectedComponents.mk (⟨k,hk.target_mem⟩ : U) :=
    Node.component_of_joined hk
  exact ⟨k,hj.trans hk,hp,hz,(congrArg (fun r => r.1) (profile_eq he')).symm.trans ha'⟩

end Chambers.Duet
