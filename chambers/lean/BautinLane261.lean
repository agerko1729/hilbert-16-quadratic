import BautinPositive261
import ExteriorGerm261

/-! The growing three-cycle side can be specified without
prescribing the number of opposite orbits. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin
open Chambers.Affine
variable {f : Coeff} {p : Plane} {z : Mark}

def Lane : Set Mark := {z | Hopf.Steps 1 0 z ∧ z.1∈U ∧ (jac z.1 z.2).1.2<0 ∧ 3≤(sizes z.1 z.2).2}

theorem Free.nest (hf : Free f p) : (field f).nest p=∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  exact fun G h => hf G h.1.1 h.2.2

theorem equal_germ {X : Type*} [TopologicalSpace X] {S T : Set X} {x : X}
    (he : ∀ᶠ z in 𝓝 x, z∈S ↔ z∈T) (h : PathGerm S x) : PathGerm T x := by
  let J := {z|z∈S ↔ z∈T}
  constructor
  · rw [mem_closure_iff_nhds]
    intro Z hZ
    obtain ⟨a,⟨ha,hj⟩,hh⟩ := mem_closure_iff_nhds.mp h.1 (Z∩J) (inter_mem hZ he)
    exact ⟨a,ha,hj.mp hh⟩
  intro W hW
  obtain ⟨V,hV,hc⟩ := h.2 (W∩J) (inter_mem hW he)
  refine ⟨V∩J,inter_mem hV he,fun a ha b hb => ?_⟩
  exact (hc a ⟨ha.2.2.mpr ha.1,ha.2.1⟩ b ⟨hb.2.2.mpr hb.1,hb.2.1⟩).mono
    (fun _ hz => ⟨hz.2.2.mp hz.1,hz.2.1⟩)

theorem lane_iff (hz : z∈Weak) (hs : Hopf.SimpleMark z.1 z.2) :
    ∀ᶠ w in 𝓝 z, w∈Hopf.grown 1 3 z.1 z.2 ↔ w∈Lane := by
  have h₀ := (free hz).nest
  obtain ⟨he,ht,hd,hj,h₁,h₂,h₃,_⟩ := hz
  obtain ⟨r,hr,h⟩ := Hopf.septic_bound he ht hd h₁ h₂ h₃.ne
  have hc : Continuous (fun w : Mark => (jac w.1 w.2).1.2) := by unfold jac;fun_prop
  filter_upwards [h,hs.upper hr,hs.rest,(hc.tendsto _).eventually (gt_mem_nhds hj)] with w hu hv hw hj
  constructor
  · intro h
    refine ⟨h.1,h.2.1,hj,?_⟩
    rw [h.2.2]
    simp [sizes,h₀]
  rintro ⟨ha,hb,_,hm⟩
  refine ⟨ha,hb,?_⟩
  have hh : (field w.1).cycles.encard≤(field z.1).cycles.encard+3 :=
    hv.1.trans (add_le_add le_rfl (hu ha.1))
  have hg := hw ha.1
  rw [h₀,ncard_empty,add_zero] at hg
  rw [←(cycles_finite z.1).cast_ncard_eq,←(cycles_finite w.1).cast_ncard_eq] at hh
  change 3≤((field w.1).nest w.2).encard at hm
  rw [←(nest_finite w.1 w.2).cast_ncard_eq] at hm
  have hhi : (field w.1).cycles.ncard≤(field z.1).cycles.ncard+3 := by exact_mod_cast hh
  have hlo : 3≤((field w.1).nest w.2).ncard := by exact_mod_cast hm
  apply Prod.ext
  · change (field w.1).cycles.encard=(field z.1).cycles.encard+3
    rw [←(cycles_finite z.1).cast_ncard_eq,←(cycles_finite w.1).cast_ncard_eq]
    exact_mod_cast (show (field w.1).cycles.ncard=(field z.1).cycles.ncard+3 by omega)
  change ((field w.1).nest w.2).encard=((field z.1).nest z.2).encard+3
  rw [h₀,encard_empty,zero_add,←(nest_finite w.1 w.2).cast_ncard_eq]
  exact_mod_cast (show ((field w.1).nest w.2).ncard=3 by omega)

theorem lane_germ (hz : z∈Weak) (hs : Hopf.SimpleMark z.1 z.2) : PathGerm Lane z :=
  equal_germ (lane_iff hz hs) (hs.three_germ hz.2.2.2.2.1 hz.2.2.2.2.2.1
    (by rw [mul_one];exact hz.2.2.2.2.2.2.1))
end Chambers.Bautin
