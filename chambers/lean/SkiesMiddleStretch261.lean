import SkiesMiddlePlatform261
import TraceBound261
import WheelBox261

/-! Pull a radial guard through a change of coordinates.
Neither the inverse image nor the test trajectory needs
to be star-shaped. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Wheel Lift
variable {f g : Coeff} {K : Set Plane} {s t : ℝ} {z : ℝ→Space}
structure Bend (f g : Coeff) (K : Set Plane) where
  o : Plane → Plane
  i : Plane → Plane
  zero : o 0=0
  cont : Continuous o
  cont' : Continuous i
  undo : LeftInverse i o
  guard : Guard g K
  clean : ∀p∈rim K,vel g p≠0
  smooth : ∀(z : ℝ→Space),Trajectory f z→∀ t,0<(z t).2→ o (affine (z t))∈rim K →
    ∀ᶠu in 𝓝 t, DifferentiableAt ℝ (o ∘ affine ∘ z) u ∧ ContinuousAt (deriv (o ∘ affine ∘ z)) u
  compare : ∀(z : ℝ→Space),Trajectory f z→∀ t,0<(z t).2→ o (affine (z t))∈closure (inner K) →
    0≤wedge (vel g (o (affine (z t)))) (deriv (o ∘ affine ∘ z) t)
  pull : ∀p∈i '' closure (inner K), p≠0→∀s:ℝ,vel f p=s • p→s<0

namespace Bend
variable (h : Bend f g K)
include h
theorem trap (hz : Trajectory f z) (hw : 0<(z s).2) (hp : h.o (affine (z s))∈inner K) (hst : s≤t) :
    h.o (affine (z t))∈inner K := by
  by_contra ht
  let q := h.o ∘ affine ∘ z
  let T := Icc s t ∩ (q ⁻¹' (inner K)ᶜ)
  have hc := h.cont.comp (affine_cont hz hw)
  have hT : IsCompact T := isCompact_Icc.inter_right ((inner_open h.guard.finiteSize.isClosed).isClosed_compl.preimage hc)
  obtain ⟨v,⟨hv,he⟩,hm⟩ := hT.exists_isLeast ⟨t,⟨hst,le_rfl⟩,ht⟩
  have hs : s < v := lt_of_le_of_ne hv.1 (by rintro rfl; exact he hp)
  have prior (u : ℝ) (hu : u ∈ Ico s v) : q u ∈ inner K := by
    by_contra ht
    exact hu.2.not_ge (hm ⟨⟨hu.1,hu.2.le.trans hv.2⟩,ht⟩)
  have hj : q v ∈ closure (inner K) := by
    apply isClosed_closure.mem_of_tendsto ((hc.tendsto v).mono_left (nhdsWithin_le_nhds (s:=Iio v)))
    filter_upwards [Ioo_mem_nhdsLT hs] with u hu
    exact subset_closure (prior _ ⟨hu.1.le,hu.2⟩)
  have hd := (h.guard.closure_cases hj).resolve_left he
  have hn := h.clean _ hd
  let B : Face := ⟨q v,h.guard.nonzero hd.1⟩
  apply B.no_touch (q:=q) h.guard.toRotor rfl ((h.guard.moving hd).resolve_right hn)
    (h.guard.through _ hd.1 hn) hs prior (h.smooth z hz v (hz.height_pos hw _) hd)
  intro u hu
  apply h.compare z hz u (hz.height_pos hw _)
  rcases hu.2.eq_or_lt with rfl|hh
  · exact hj
  exact subset_closure (prior u ⟨hu.1,hh⟩)
theorem launch (hf : Rotor f) :
    ∃ z,Trajectory f z ∧ 0<(z 0).2 ∧ h.o (affine (z 0))∈inner K ∧ 0<spin f (affine (z 0)) := by
  obtain ⟨v,hv,ha⟩ := has_root f
  have he : Continuous (fun r : ℝ=>h.o (r • v)) := h.cont.comp (continuous_id.smul continuous_const)
  have hh : ∀ᶠr:ℝ in 𝓝 0,h.o (r • v)∈inner K :=
    he.continuousAt.eventually_mem ((inner_open h.guard.finiteSize.isClosed).mem_nhds (by simp [h.zero,h.guard.origin]))
  obtain ⟨r,hr,hj⟩ := (eventually_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0) |>.and (hh.filter_mono nhdsWithin_le_nhds)).exists
  let p := r • v
  have hp : 0 < spin f p := by
    rw [show p=r • v from rfl,hf.scale,ha,mul_zero,add_zero]
    exact mul_pos (sq_pos_of_pos hr) (hf.rot _ hv)
  obtain ⟨z,hz,hz'⟩ := Solution.complete f (up_disk p)
  have hw : 0 < (z 0).2 := by rw [hz]; exact up_pos _
  have he : affine (z 0) = p := by rw [hz,affine_up]
  have hm : compact f (z 0) ≠ 0 := by
    intro ht
    have hv := (finite_zero hw.ne' ht).2
    rw [he] at hv
    exact spin_move hp hv
  exact ⟨z,hz'.trajectory hm,hw,by rwa [he],by rwa [he]⟩

theorem runs (hr : Rotor f) (hd : 0<det f 0) (ht : 0<tr f 0) (hf : (zeros f).Finite) :
    ∃G,(field f).PeriodicOrbit G := by
  obtain ⟨z,hz,hw,hp,ha⟩ := h.launch hr
  obtain ⟨d,hD,hE⟩ := energy_floor ⟨hr.base,hd,ht⟩ hz hw
  let R := h.i '' closure (inner K)
  have hm (t : ℝ) (ht : 0≤t) : affine (z t)∈R :=
    ⟨_,subset_closure (h.trap hz hw hp ht),h.undo _⟩
  have hv (t : ℝ) (ht : 0≤t) : 0<spin f (affine (z t)) := by
    rcases ht.eq_or_lt with rfl|ht
    · exact ha
    apply FourCycles.Excursion.upcross (f:=fun t=>spin f (affine (z t))) ht (fun u _=>spin_diff hz hw u) _ ha.le
    intro u hu he
    have hw := hz.height_pos hw u
    have hn : affine (z u)≠0 := fun he=>hz.affine_moving hw.ne' (he.symm ▸ hr.base)
    obtain ⟨r,hv⟩ := Equator.proportional hn he
    rw [(spin_d hr hz hw he hv).deriv]
    exact neg_pos.mpr (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hw
      (h.pull _ (hm _ hu.1) hn r hv)) (hr.rot _ hn))
  let S := R ∩ {p|0≤spin f p} ∩ {p|d≤Collar.energy f 0 p}
  have hc : Continuous (Collar.energy f 0) := by unfold Collar.energy Collar.metric Collar.dot act;fun_prop
  have hS : IsCompact S := ((h.guard.compact_inner.image h.cont').inter_right (isClosed_le continuous_const
    (spin_cont f))).inter_right (isClosed_le continuous_const hc)
  have hB : Box f S := by
    refine ⟨hr,hS,?_,fun _ hx=>hx.1.2⟩
    intro x hx he
    have hn : x≠0 := by
      rintro rfl
      have hh : d≤Collar.energy f 0 0 := hx.2
      simp [Collar.energy,Collar.metric,Collar.dot,act_zero] at hh
      exact hD.not_ge hh
    exact lt_irrefl _ (h.pull _ hx.1.1 hn 0 (by simp [he]))
  obtain ⟨G,hG,_⟩ := hB.forward hf hz hw ((eventually_ge_atTop 0).mono (fun t ht=>⟨⟨hm t ht,(hv t ht).le⟩,hE t ht⟩))
  exact ⟨G,hG⟩
end Bend
end Chambers.Skies.Median