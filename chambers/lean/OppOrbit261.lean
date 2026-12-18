import OppModel261
import WithOuter261
open Set
noncomputable section
namespace Chambers.Opposite
open Chambers.Affine
open Chambers.Offset (form)
open FourCycles (DoubleParams)
variable {p : DoubleParams} {y : ℝ}
namespace Root
variable (R : Root p y) {G : Set Plane}
include R

theorem center (hp : (field (form p)).PeriodicOrbit G) :
    FourCycles.Surrounds G (mark p y) := by
  obtain ⟨m,⟨hm,_⟩,hh,_⟩ := FourCycles.periodic_orbit_mark hp
  rcases R.where_is ((field_eval _ _).symm.trans hm) with rfl|rfl
  · exact (exclude R.shape.opp R.frac hm R.shape.opp.1 hp hh).elim
  exact hh

theorem hyper (hp : (field (form p)).PeriodicOrbit G) :
    (field (form p)).hyperbolic G := by
  have hz := (field_eval _ _).trans R.mark_eq
  have hc := R.center hp
  rw [Offset.form_field] at hp hz ⊢
  exact R.shape.hyperbolic (m:=mark p y) R.pos R.lo.ne' hz hc hp

theorem nest (hp : (field (form p)).PeriodicOrbit G) :
    G ∈ p.field.nest (mark p y) := by
  have hn := Capture.nonneutral_of_hyperbolic (fun _ h => R.hyper h)
  rw [← Offset.form_field]
  exact ⟨Return.orbit_isolated hn hp,(field_eval _ _).trans R.mark_eq,R.center hp⟩

theorem positive (hp : (field (form p)).PeriodicOrbit G) : G ⊆ {x | 0 < x.2} := by
  have hc := R.center hp
  rw [Offset.form_field] at hp
  obtain ⟨z,hz,hn,⟨t,hT,hper⟩,rfl⟩ := hp
  rintro _ ⟨u,rfl⟩
  exact Offset.above (p:=p) (m:=mark p y) ⟨z,hz,hn,t,hT,hper⟩ hc R.pos u

end Root

theorem Box.outer (h : Box p) (hi : ¬badInfinity (form p)) :
    Hopf.WithOuter (form p) (mark p p.K) := by
  obtain ⟨y,R⟩ := h.toTest.nonempty
  obtain ⟨G,hG⟩ := existence (h.model R) R.finite
  refine ⟨h.toTest.base,h.baseDet,?_,?_,hi,h.free R,h.shape.opp.1,
    ⟨G,hG,R.hyper hG,R.positive hG,?_⟩,?_⟩
  · rw [trace h.toTest h.shape.opp.1.ne,sub_self,mul_zero,zero_div]
  · intro z hz
    rcases R.where_is hz with rfl|rfl
    · exact h.baseDet.ne'
    rw [← Box.det_eq]; exact (h.companion R).ne'
  · intro H hH
    exact h.shape.unique (m:=mark p y) R.pos R.lo.ne' (R.nest hH) (R.nest hG)
  intro z hz _ ht
  exact (R.where_is hz).resolve_right fun he => R.negative.ne (he ▸ ht)

end Chambers.Opposite
