import SctHeight261

/-! One double-cycle component for all strict weak
    attractors with positive saddle trace. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.RawBase
variable {r s : RawBase} {p : Wall} {f : Coeff} {a b : ℝ}

theorem wide_connected : IsPreconnected {p : Wall | wide p} := by
  apply Convex.isPreconnected
  intro p hp q hq a b ha hb hab
  have pos (x y : ℝ) (hx : 0<x) (hy : 0<y) : 0<a*x+b*y := by
    rcases ha.eq_or_lt with rfl|ha
    · have : b=1 := by linarith only [hab]
      simpa [this] using hy
    exact add_pos_of_pos_of_nonneg (mul_pos ha hx) (mul_nonneg hb hy.le)
  refine ⟨pos _ _ hp.1 hq.1,pos _ _ hp.2.1 hq.2.1,?_⟩
  change a*p.2.2+b*q.2.2<a*p.2.1+b*q.2.1
  linarith only [pos _ _ (sub_pos.mpr hp.2.2) (sub_pos.mpr hq.2.2)]

theorem Excellent.transfer {W : Set RawBase} (hw : IsPreconnected W) (hu : ∀ r∈W, Excellent r)
    (hr : r∈W) (hs : s∈W) : r.lift.Carries f ↔ s.lift.Carries f := by
  have hc : ContinuousOn lift W := fun _ h => (hu _ h).root.1.contLift.continuousWithinAt
  have h := hw.image _ hc
  have hk : ∀ x∈lift '' W, x.Supported := by rintro _ ⟨u,hu',rfl⟩;exact (hu _ hu').support
  have h₁ := mem_image_of_mem lift hr
  have h₂ := mem_image_of_mem lift hs
  exact ⟨fun hg => hg.transfer h hk h₁ h₂,fun hg => hg.transfer h hk h₂ h₁⟩

theorem Excellent.rise (hr : Excellent (board a p)) (hab : a≤b) :
    (board a p).lift.Carries f ↔ (board b p).lift.Carries f := by
  let g := fun a => board a p
  have hc : Continuous g := by unfold g board;fun_prop
  apply Excellent.transfer (isPreconnected_Icc.image _ hc.continuousOn) _
    (mem_image_of_mem g (left_mem_Icc.mpr hab)) (mem_image_of_mem g (right_mem_Icc.mpr hab))
  rintro _ ⟨c,hc,rfl⟩;exact hr.grows hc.1

theorem Excellent.same (hr : r.Excellent) (hs : s.Excellent) :
    r.lift.Carries f ↔ s.lift.Carries f := by
  let a := max r.1.1 s.1.1
  let g := fun p => board (max a (height p)) p
  have h₁ : r.lift.Carries f ↔ (g r.face).lift.Carries f :=
    Excellent.rise (p:=r.face) (a:=r.1.1) hr ((le_max_left ..).trans (le_max_left ..))
  have h₂ : s.lift.Carries f ↔ (g s.face).lift.Carries f :=
    Excellent.rise (p:=s.face) (a:=s.1.1) hs ((le_max_right ..).trans (le_max_left ..))
  rw [h₁,h₂]
  have hc : ContinuousOn g {p | wide p} := by
    intro p hp
    have hv := wide.cont hp
    apply ContinuousAt.continuousWithinAt
    unfold g board;fun_prop
  apply Excellent.transfer (wide_connected.image _ hc) _
    (mem_image_of_mem _ hr.well) (mem_image_of_mem _ hs.well)
  rintro _ ⟨p,hp,rfl⟩
  exact (wide.height hp).grows (le_max_right ..)

end Chambers.Sct.RawBase

namespace Chambers.Sct.Base
variable {P Q : Base} {f g : Coeff}

theorem Valid.same (h : P.Valid) (hd : 0<P.d) (hf : P.first<0)
    (k : Q.Valid) (kd : 0<Q.d) (kf : Q.first<0) : P.Carries f ↔ Q.Carries f := by
  have ht := (RawBase.excellent h hd hf).same (f:=f) (RawBase.excellent k kd kf)
  rwa [h.lift,k.lift] at ht

def access (f : Coeff) := ∃ P : Base, P.Valid ∧ 0<P.d ∧ P.first<0 ∧ P.Carries f

theorem access.unique (h : access f) (k : access g) : JoinedIn U f g := by
  obtain ⟨P,h,hd,hf,hh⟩ := h
  obtain ⟨Q,k,kd,kf,kk⟩ := k
  exact ((h.same hd hf k kd kf).mp hh).unique kk

end Chambers.Sct.Base
