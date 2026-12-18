import SecExpansion261

/-! Local compactness of nonexpanding orbits through
a specified point, even when there are saddle loops. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Limit
open Chambers.Return
variable {f : Coeff} {p : Space}

def pointed (f : Coeff) (p : Space) :=
  ∃ z T, ClosedOrbit f z T ∧ growth f z T≤1 ∧ z 0=p

theorem pointed_limit (h₁ : ¬badFinite f) (h₂ : ¬badInfinity f) (h₃ : ExpandingSaddles f)
    (he : ∃ᶠ w : Coeff × Space in 𝓝 (f,p), pointed w.1 w.2) :
    ∃ z T, ClosedOrbit f z T ∧ z 0=p := by
  obtain ⟨D,hD⟩ := expanding_bound h₁ h₂ h₃
  by_contra hn
  apply he
  apply Filter.mem_iff_ultrafilter.mpr
  intro l hl
  apply Ultrafilter.eventually_not.mpr
  intro hh
  obtain ⟨z,hz⟩ := hh.choice
  obtain ⟨T,hT⟩ := hz.choice
  have hf : Tendsto Prod.fst (l:Filter (Coeff × Space)) (𝓝 f) := continuousAt_fst.tendsto.mono_left hl
  have hp : Tendsto Prod.snd (l:Filter (Coeff × Space)) (𝓝 p) := continuousAt_snd.tendsto.mono_left hl
  have hz := hT.mono fun _ h => h.1
  have hd : ∀ᶠ n in (l:Filter (Coeff × Space)), T n∈Icc 0 D := by
    filter_upwards [hT,hf.eventually hD] with n ht hb
    exact ⟨ht.1.pos.le,(hb _ _ ht.1 ht.2.1).le⟩
  obtain ⟨x,hx,hx'⟩ := Solution.extract (hz.mono fun _ h => h.toTrajectory.solution) hf
  have h₀ : x 0=p := tendsto_nhds_unique (hx' 0) (hp.congr' (hT.mono fun _ h => h.2.2.symm))
  have hm := not_stationary h₁ h₂ hf hz (hd.mono fun _ h => h.2) hx hx'
  obtain ⟨P,hP⟩ := closed_of_limit hf hz hd hm hx'
  exact hn ⟨x,P,hP,h₀⟩

end Chambers.Limit

namespace Chambers.SecPair.Route
open Chambers.Wheel Node.Elliptic
variable {L : Route} {t x : ℝ} {K : Set Plane}

theorem good_finite (ht : t∈L.interval) : ¬badFinite (L.F t) :=
  (show Node.Source (L.F t) 0 from ⟨(L.sole _ ht).1,(L.sole _ ht).2.1,L.trace _ ht,(L.sole _ ht).2.2⟩).goodFinite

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

theorem recover (ht : t∈L.interval) (hx : 0≤x) (hs : Limit.ExpandingSaddles (L.F t))
    (he : ∃ᶠ w : ℝ × ℝ in 𝓝 (t,x), Limit.pointed (L.F w.1) (Lift.up (peg w.2))) :
    ∃ K, L.Crossing t x K := by
  let pair := fun w : ℝ × ℝ => (L.F w.1,Lift.up (peg w.2))
  have hc : Continuous pair := (L.cont.comp continuous_fst).prodMk
    (Lift.continuous_up.comp (continuous_snd.prodMk continuous_const))
  obtain ⟨z,T,hz,hp⟩ := Limit.pointed_limit (good_finite ht) (L.good _ ht) hs ((hc.tendsto (t,x)).frequently he)
  have hG := L.guard ht hz.projects
  have hm : peg x∈range (affine ∘ z) := ⟨0,by rw [comp_apply,hp,Lift.affine_up]⟩
  have hy : 0<x := hx.lt_of_ne (fun he => hG.nonzero hm (by rw [←he];rfl))
  exact ⟨_,ht,hy,hz.projects,hG.orbit_rim hz.projects hm⟩

end Chambers.SecPair.Route
