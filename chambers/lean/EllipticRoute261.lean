import EllipticOpen261
import EllipticGeneric261
import EllipticForce261
import OneStrongClean261

/-! The strong rotation stays inside the same regular chamber.
A forced orbit in the generic chart excludes neutral returns. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Node.Elliptic
open Chambers.Affine Wheel
variable {f : Coeff} {a b t : ℝ}

def Sole (f : Coeff) := vel f 0=0 ∧ 0<det f 0 ∧
  ∀ p, vel f p=0 → p≠0 → det f p<0

theorem Sole.simple (h : Sole f) : SimpleZeros f := by
  intro p hp
  by_cases he : p=0
  · rw [he];exact h.2.1.ne'
  exact (h.2.2 p hp he).ne

theorem Sole.near (h : Sole f) (hl : LeadingRegular f) :
    ∀ᶠ g in 𝓝 f, vel g 0=0 → Sole g := by
  obtain ⟨b,hb,hbij⟩ := Zeros.exists_bijections hl h.simple
  have hh : ∀ᶠ g in 𝓝 f, ∀ p ∈ zeros f, p ≠ 0 → det g (b p g)<0 := by
    apply (Zeros.finite hl h.simple).eventually_all.mpr
    intro p hp
    by_cases he : p=0
    · exact Eventually.of_forall fun _ hn => (hn he).elim
    have hc := (continuousAt_id.prodMk (hb p hp).continuous).tendsto
    rw [(hb p hp).start] at hc
    exact (hc.eventually (Zeros.det_continuous.continuousAt.eventually_lt_const
      (h.2.2 p hp he))).mono fun _ h _ => h
  have ht := (continuous_id.prodMk continuous_const : Continuous (fun g : Coeff => (g,(0:Plane)))).tendsto f
  filter_upwards [hh,hbij,ht.eventually (hb 0 h.1).unique,
    ht.eventually (Zeros.det_continuous.continuousAt.eventually_const_lt h.2.1)] with g hh hb he hd hg
  refine ⟨hg,hd,?_⟩
  intro p hp hn
  obtain ⟨q,hq,rfl⟩ := hb.2.2 hp
  exact hh q hq (by rintro rfl;exact hn (he hg))

theorem Sole.surrounds (h : Sole f) (G : Set Plane) (hg : (field f).PeriodicOrbit G) :
    FourCycles.Surrounds G 0 := by
  obtain ⟨m,⟨hm,hd⟩,hs,_⟩ := FourCycles.periodic_orbit_mark hg
  rw [field_eval] at hm
  rw [field_det] at hd
  have he : m=0 := by by_contra hn;nlinarith only [h.2.2 m hm hn,hd,sq_nonneg ((field f).trace m)]
  rwa [he] at hs

theorem Usable.regular (h : Usable f) (hs : Sole f) (ht : tr f 0≠0)
    (hi : ¬badInfinity f) (hc : ¬circuit f) (hr : Tests.Forced f 0) : f ∈ U := by
  have ha : ¬badFinite f := by
    rintro ⟨q,hq,h|⟨h,h'⟩⟩
    · exact hs.simple q hq h
    by_cases he : q=0
    · exact ht (he ▸ h')
    exact (hs.2.2 q hq he).not_gt h
  have hb := hr.robust ha hi hc hs.surrounds
  obtain ⟨A,u,g,_,hp,hg,hq,hd,hp',hj,hm⟩ := h
  have hpolar : 1+2*g 3≠0 := by intro he; apply hp';linarith only [he]
  have hz : vel g (act A 0+u)=0 := by rw [hp.forward,hs.1,act_zero]
  have hh := Tests.rect_clean hg hq hd hj hpolar hm hz ((hp.eigenvalues 0).1.trans_ne ht) (hb.push hp)
  have hn := (Tests.Clean.unpush hp hh).no_neutral hs.surrounds
  exact (regular_iff _).mpr (by rintro (h|h|h|h) <;> contradiction)

namespace Launch
variable (h : Launch a b f)
include h

theorem sole (t : ℝ) : Sole (F a b f t) :=
  ⟨by rw [F,SaddleForm.vel_left,h.rotor.base,act_zero],h.determinant_pos t,h.others t⟩

theorem usable (hl : leadingTag f=0) (hc : code a (F a b f t)≠0) : Usable (F a b f t) :=
  chart h.definite (Elliptic.factor h.factor t) hc (h.infinity _).1 ((h.lead _).trans hl) (h.infinity _).2

theorem ready (hl : leadingTag f=0) (hc : Clean a b f) (ht : t ∈ Ico 0 (reachTime a b f)) :
    F a b f t ∈ U := by
  rcases ht.1.eq_or_lt with rfl|ht'
  · rw [start];exact h.regular
  rcases hc t ⟨ht',ht.2.le⟩ with hu|he
  · exact hu
  exact (h.usable hl he).regular (h.sole t) (h.lower ht.2).2.2.1.ne'
    (h.infinity t).1 (h.no_circuit ⟨ht',ht.2.le⟩) (h.forced ⟨ht',ht.2⟩)

theorem advance (hl : leadingTag f=0) (hc : Clean a b f) (ht : t ∈ Ico 0 (reachTime a b f)) :
    JoinedIn U f (F a b f t) := by
  have hv : Continuous (fun r => F a b f (r*t)) := (continuousF _ _ _).comp (continuous_id.mul continuous_const)
  apply JoinedIn.ofLine hv.continuousOn (by simp [start]) (by simp)
  rintro _ ⟨x,hx,rfl⟩
  exact h.ready hl hc ⟨mul_nonneg hx.1 ht.1,(mul_le_of_le_one_left ht.1 hx.2).trans_lt ht.2⟩

theorem endpoint (hl : leadingTag f=0) (hc : Clean a b f) :
    Usable (F a b f (reachTime a b f)) := by
  rcases hc _ ⟨h.duration,le_rfl⟩ with hu|he
  · have hv := (regular_iff _).mp hu
    exact (hv (.inl ⟨0,(h.sole _).1,.inr ⟨h.determinant_pos _,h.at_end⟩⟩)).elim
  exact h.usable hl he

end Launch
end Chambers.Node.Elliptic
