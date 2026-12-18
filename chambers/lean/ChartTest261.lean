import ChartQuartic261
import Spec261

/-! Finite tables of nodal representatives. -/
open Set
noncomputable section
namespace Chambers.Chart
open Chambers.Affine
variable {f : Coeff} {S P N : Set Plane} {w : Profile} {i : ℕ}

structure Test (f : Coeff) (S P N : Set Plane) : Prop where
  form : Form f
  cover : ∀ p, vel f p = 0 → p ∈ S ∨ p ∈ P ∨ p ∈ N
  saddles : ∀ p ∈ S, vel f p = 0 ∧ det f p < 0
  sources : ∀ p ∈ P, vel f p = 0 ∧ 0 < det f p ∧ 0 < tr f p ∧ 4*det f p ≤ tr f p^2
  sinks : ∀ p ∈ N, vel f p = 0 ∧ 0 < det f p ∧ tr f p < 0 ∧ 4*det f p ≤ tr f p^2

theorem Test.spec (h : Test f S P N) : Spec f S P N :=
  ⟨h.cover,h.saddles,fun p hp => ⟨(h.sources p hp).1,(h.sources p hp).2.1,(h.sources p hp).2.2.1⟩,
    fun p hp => ⟨(h.sinks p hp).1,(h.sinks p hp).2.1,(h.sinks p hp).2.2.1⟩⟩

theorem Test.empty (h : Test f S P N) : f ∈ emptySubset := by
  refine nonfocal_empty ?_ (fun p hp ht => h.spec.hyper ⟨p,hp,.inl ht⟩) h.form.infty.1
  intro p hp
  rcases h.cover p hp with hg|hg|hg
  · linarith only [(h.saddles _ hg).2,sq_nonneg (tr f p)]
  · exact (h.sources _ hg).2.2.2
  exact (h.sinks _ hg).2.2.2

theorem Test.marks (h : Test f S P N) : Chart.marks f = P ∪ N := by
  ext p
  constructor
  · rintro ⟨hp,hd⟩
    exact (h.cover _ hp).resolve_left (fun hs => hd.not_gt (h.saddles _ hs).2)
  rintro (hp|hp)
  · exact ⟨(h.sources _ hp).1,(h.sources _ hp).2.1⟩
  exact ⟨(h.sinks _ hp).1,(h.sinks _ hp).2.1⟩

theorem Test.profile (h : Test f S P N) :
    Chambers.profile f = (3,S.ncard,P.ncard,N.ncard) := by
  simp [Chambers.profile,h.form.infty.2,h.spec.counts]

open Classical in
theorem Test.realize (h : Test f S P N) (hw : (3,S.ncard,P.ncard,N.ncard) = w)
    (hi : (if Mixed w then mixed f else 0) + (if Double w then double f else 0) +
      (if Triple w then triple f else 0) = i) : Realized w i := by
  refine ⟨f,h.empty,h.profile.trans hw,?_⟩
  rw [ink_read h.empty.1 h.form,h.profile,hw]
  exact hi

variable (j d e k b c a : ℝ) (p : Plane)
theorem rect_vel : vel (rect j d e k b c a) p =
    (k*p.1^2+b*p.1*p.2+c*p.2^2+d*p.1+e*p.2+j,p.1*p.2+a) := by
  ext <;> simp [rect,vel,hom] <;> ring

theorem rect_det : det (rect j d e k b c a) p =
    2*k*p.1^2-2*c*p.2^2+d*p.1-e*p.2 := by simp [rect,det]; ring

theorem rect_tr : tr (rect j d e k b c a) p =
    (2*k+1)*p.1+b*p.2+d := by simp [rect,tr]; ring

theorem rect_ang : ang (rect j d e k b c a) p =
    p.2*((1-k)*p.1^2 - b*p.1*p.2-c*p.2^2) := by simp [rect,ang,hom]; ring

theorem rect_q (x : ℝ) : quartic (rect j d e k b c a) x =
    k*x^4+d*x^3+(j-b*a)*x^2-e*a*x+c*a^2 := by simp [quartic,rect]

theorem rect_form : Form (rect j d e k b c a) ↔
    (0 < k ∧ k < 1 ∧ 0 < c) ∨ (1 < k ∧ c < 0) := by simp [Form,Rect,Either,rect]
theorem rect_a : rect j d e k b c a 6 = a := rfl

end Chambers.Chart
