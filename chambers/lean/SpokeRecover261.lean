import SpokeLane261
import SpokeLimit261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Limit.Localized
variable {f : Coeff} {S : Set Space}
theorem bounded (h₁ : SimpleZeros f) (h₂ : ¬badInfinity f) (h₃ : Expands f S) (hc : IsClosed S) :
    ∃r:ℝ,∀ᶠ g in 𝓝 f,∀p∈disk,pointed S g p → (affine p).1≤r := by
  have he : ∀ᶠ v : Coeff × ℝ in 𝓝 (f,0),∀q∈disk,pointed S v.1 q → v.2*(affine q).1<1 := by
    apply disk_compact.eventually_forall_of_forall_eventually
    intro q _
    by_cases hq : q.2=0
    · have ht : ∀ᶠ v : Coeff × Space in 𝓝 (f,q), ¬pointed S v.1 v.2 := by
        by_contra! hn
        obtain ⟨z,T,hz,hz'⟩ := pointed_limit h₁ h₂ h₃ hc (fun e => e.2.1.ne' hq) hn
        exact (hz.interior 0).ne' (by rw [hz',hq])
      have hu : Continuous (fun w : (Coeff × ℝ) × Space => (w.1.1,w.2)) := by fun_prop
      filter_upwards [(hu.tendsto ((f,0),q)).eventually ht] with w hw hv
      exact (hw hv).elim
    have hv : ContinuousAt (fun w : (Coeff × ℝ) × Space => w.1.2*(affine w.2).1) ((f,0),q) := by
      unfold affine;fun_prop
    exact (hv.eventually_lt_const (show 0*(affine q).1<1 by simp)).mono fun _ ht _ => ht
  rw [nhds_prod_eq] at he
  obtain ⟨P,hP,Q,hQ,h⟩ := eventually_prod_iff.mp he
  have ht : ∀ᶠ d in 𝓝[>] (0:ℝ), 0<d := self_mem_nhdsWithin
  obtain ⟨d,hd,hq⟩ := (ht.and (hQ.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨1/d,hP.mono (fun _ hg p hp hu => (le_div_iff₀ hd).mpr (by
    rw [mul_comm];exact (h hg hq p hp hu).le))⟩
end Chambers.Limit.Localized
namespace Chambers.Spoke.Route
open Chambers.Wheel
variable {L : Route} {t x : ℝ} {K : Set Plane} {S : Set Space}
theorem Crossing.lift (h : L.Crossing t x K) : ∃ z T, ClosedOrbit (L.F t) z T ∧
    range (affine ∘ z)=K ∧ z 0=Lift.up (peg x) := by
  obtain ⟨z,T,hz,hK⟩ := Lift.of_periodic h.periodic
  obtain ⟨u,hu⟩ := hK.symm.subset (mem_image_of_mem Lift.up h.rim.1)
  refine ⟨_,_,hz.shift u,?_,by simpa using hu⟩
  rw [←lift_eq hK]
  ext p
  constructor
  · rintro ⟨s,rfl⟩;exact mem_range_self (s+u)
  rintro ⟨s,rfl⟩
  exact ⟨s-u,by simp⟩

theorem recover (hclosed : IsClosed S) (ht : t∈L.interval) (hx : 0≤x) (hs : Limit.Localized.Expands (L.F t) S)
    (he : ∃ᶠ w : ℝ × ℝ in 𝓝 (t,x), Limit.Localized.pointed S (L.F w.1) (Lift.up (peg w.2))) :
    ∃ K, L.Crossing t x K := by
  let pair := fun w : ℝ × ℝ => (L.F w.1,Lift.up (peg w.2))
  have hc : Continuous pair := (L.cont.comp continuous_fst).prodMk
    (Lift.continuous_up.comp (continuous_snd.prodMk continuous_const))
  have hne : ¬Limit.weak (L.F t) (Lift.up (peg x)) := by
    intro hw
    have hz := (finite_zero hw.2.1.ne' hw.1.2).2
    rw [Lift.affine_up] at hz
    rcases hx.eq_or_lt with he|he
    · have hr := hw.2.2.2
      rw [Lift.affine_up,←he] at hr
      exact (L.trace _ ht).ne' hr
    have hm := L.up _ ht x he
    simp [spin,hz,Affine.wedge] at hm
  obtain ⟨z,T,hz,hp⟩ := Limit.Localized.pointed_limit (L.simple _ ht) (L.good _ ht) hs hclosed hne ((hc.tendsto (t,x)).frequently he)
  have hm : peg x∈range (affine ∘ z) := ⟨0,by rw [comp_apply,hp,Lift.affine_up]⟩
  have hy : 0<x := hx.lt_of_ne (by
    intro e
    rw [←e,show peg 0=0 from rfl] at hm
    obtain ⟨u,hu⟩ := hm
    have hv := hz.toTrajectory.affine_moving (hz.interior u).ne'
    change affine (z u)=0 at hu
    rw [hu] at hv
    exact hv (L.rotor _ ht).base)
  have hG := L.guard ht hz.projects (L.polar _ ht _ hz.projects _ hy hm)
  exact ⟨_,ht,hy,hz.projects,hG.orbit_rim hz.projects hm⟩

end Chambers.Spoke.Route
