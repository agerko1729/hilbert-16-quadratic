import WashEnter261
import WashSpeed261
import FourCycles.CutCurvatures
import FourCycles.PuncturedDisk
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Wheel.Wash
open Chambers.Affine
variable {f g:Coeff} {K:Set Plane} {x:ℝ→Plane} {v p:Plane} {t a b:ℝ}
def zone (g:Coeff) (K:Set Plane) (c:ℝ):Set Plane:=closure (inner K)∩{p|0≤margin g c p}
theorem compact_zone (h:Guard f K) (c:ℝ):IsCompact (zone g K c):=
  h.compact_inner.inter_right (isClosed_le continuous_const (by unfold margin spin wedge vel hom Affine.sq;fun_prop))
theorem zone_turns {c:ℝ} (hc:0<c):FourCycles.Rotation.Turns (field g) (zone g K c \ {0}):=by
  intro p hp
  rw [field_eval]
  change spin g p≠0
  exact (lt_of_lt_of_le (mul_pos hc (Affine.sq_pos hp.2)) (sub_nonneg.mp hp.1.2)).ne'
theorem zone_trap (h:Guard f K) (hr:Rotor g) (he:Enters g f K) {c:ℝ}
    (hm:∀p∈closure (inner K),p≠0 → margin g c p=0 → 0<turn g c p):
    (field g).Traps (zone g K c):=by
  intro z a b hz ha t ht
  have hk:=trapped h he hz ha.1
  refine ⟨hk t ht,?_⟩
  rcases ht.1.eq_or_lt with rfl|hh
  · exact ha.2
  have h₀:(field g).ArcODE (fun _=>0) a b:=by
    intro u _
    rw [field_eval,hr.base]
    exact hasDerivAt_const ..
  by_cases hv:z a=0
  · have ha:=FourCycles.Field.segment_unique hz h₀ hv ht
    change 0≤margin g c (z t)
    rw [ha];simp [margin,spin,wedge,Affine.sq]
  have hd (u:ℝ) (hu:u∈Icc a t):HasDerivAt (margin g c ∘ z) (turn g c (z u)) u:=
    arc_turn ((field_eval ..) ▸ hz u ⟨hu.1,hu.2.trans ht.2⟩) c
  change 0≤margin g c (z t)
  apply le_of_lt
  apply FourCycles.Excursion.CutFlight.upcrossAt (f:=margin g c ∘ z) hh (fun u hu=>(hd u hu).continuousAt) _ ha.2
  intro u hu hu'
  rw [(hd u hu).deriv]
  apply hm _ (hk u ⟨hu.1,hu.2.trans ht.2⟩) _ hu'
  intro he
  exact hv (FourCycles.Field.segment_unique_left
    (fun w hw=>hz w ⟨hw.1,hw.2.trans (hu.2.trans ht.2)⟩)
    (fun w hw=>h₀ w ⟨hw.1,hw.2.trans (hu.2.trans ht.2)⟩) he (left_mem_Icc.mpr hu.1))
theorem secure (h:Guard f K) (hr:Rotor g) (he:Enters g f K) (hh:RadialPull g K)
    (hp:p∈closure (inner K)) (hv:0<spin g p):∃D:Set Plane,IsCompact D ∧
      (field g).Traps D ∧ FourCycles.Rotation.Turns (field g) (D \ {0}) ∧ p∈D:=by
  have hk:∀ᶠ c in 𝓝 (0:ℝ),0<margin g c p:=
    (show ContinuousAt (fun c=>margin g c p) 0 from by unfold margin;fun_prop).eventually_const_lt (by simpa [margin] using hv)
  obtain ⟨c,⟨ha,hb⟩,hc⟩:=(((hk.and (ready h hr hh)).filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (s:=Ioi (0:ℝ)))).exists
  exact ⟨zone g K c,compact_zone h c,zone_trap h hr he hb,zone_turns hc,hp,ha.le⟩
end Chambers.Wheel.Wash