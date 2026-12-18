import CrowdLowerFree261
import OvalBlock261
import ForcedRay261

/-! A negative-shear tangency disappears under tipping.
This excludes neutrality under robust existence. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Offset (Raw)
open Tests (chart)
open FourCycles (launch)
variable {p : Raw} {m : Plane} {w : Binest.Data} {t : ℝ}
theorem robust_fold (w : Wing p m) (h : Tests.Robust p.make m) : Tests.Clean (field p.make) m := by
  intro G hs P r hr hd
  obtain ⟨x,hx,hM,hh,hd,hc,hu⟩ := w.fold hs (Tests.spec p ▸ hr) hd
  have hneg := ChamberInputs.tipped_disappears w.station w.high hx hh hd hc
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hneg
  have hv : ((field p.make).eval (launch m x)).2 ≠ 0 := by
    rw [Tests.spec,FourCycles.Perko.Chart.launch_vertical w.station]
    exact (mul_pos hx w.high).ne'
  have h₁ := h _ hr.1 hs (fun H hH hs=>hu H (Tests.spec p ▸ hH) hs) _ hM
  have h' := h₁.ray hr.1 hM hv (inter_mem (Ioi_mem_nhds hx) hV)
  have he : ∀ᶠ t in 𝓝[<] (0:ℝ),False := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds hU,
      ((shear_limit p).eventually h').filter_mono nhdsWithin_le_nhds] with t ht ht' hT
    have he := ((chart p).tipped_stationary t m).mpr w.station
    obtain ⟨H,hH,hS,y,⟨hy,hy'⟩,hL⟩ := hT (by rwa [←field_eval,Tests.spec,shear_top])
    rw [Tests.spec,shear_top] at hH
    have hf := FourCycles.Confinement.periodic_fixed hH hS he ((chart p).tipped t).hor_T hy hL
    exact (hUV (show (t,y) ∈ U ×ˢ V from ⟨ht',hy'⟩) ht).ne hf
  exact he.exists.choose_spec

theorem robust_clean (h : Oval p) (hf : Full p.make) (hb : p.B≠0)
    (hz : vel p.make m=0) (hy : 0<m.2) (ht : tr p.make m≠0) (hr : Tests.Robust p.make m) :
    Tests.Clean (field p.make) m := by
  rcases lt_or_gt_of_ne hb with hb|hb
  swap
  · exact (strict h hb hf hz hy ht).clean
  rcases lt_or_gt_of_ne ht with ht|ht
  swap
  · exact (h.neg_strict hb hz hy ht).clean
  intro G hs P r hP
  have hv : Wing p m := ⟨h,hb,hy,by rwa [←Tests.spec,field_eval],by rwa [←Tests.spec,field_trace],
    carries_iff.mpr ⟨G,hP.1,hs⟩⟩
  exact robust_fold hv hr _ hs _ _ hP

def Alone (f : Coeff) (m : Plane) : Prop := ∀G, (field f).PeriodicOrbit G → FourCycles.Surrounds G m
theorem Roots.alone (h : Roots w) (ho : Oval (w.chart t)) (ht : 0<tr (w.F t) w.b)
    (ha : Tests.At (w.F t) w.a) : Alone (w.F t) w.a := by
  intro G hG
  obtain ⟨q,⟨hz,hd⟩,hh,_⟩ := FourCycles.periodic_orbit_mark hG
  rw [field_trace,field_det] at hd
  rcases h.focus_eq ho ((field_eval _ _).symm.trans hz) hd with rfl|rfl
  · exact hh
  exact (h.unfed ho ht (h.before ho ha) (carries_iff.mpr ⟨G,hG,hh⟩)).elim

theorem Roots.free_upper (h : Roots w) (ho : Oval (w.chart t)) (ht : 0<tr (w.F t) w.b)
    (ha : Tests.At (w.F t) w.a) (hu : Wheel.Safe (w.F t) w.a) : ¬circuit (w.F t) := by
  intro hc
  obtain ⟨N⟩ := network_of_circuit hc
  have hs := h.simple t
  obtain ⟨u,K,hz,hf,hk,hj⟩ := Wheel.anchored_network (interior ho hs (h.full t) N) hs ho.infinity ha.zero ha.det
  rw [Node.Focus,trace_jac,determinant_jac] at hf
  rcases h.focus_eq ho hz hf with rfl|rfl
  · exact hu K hk hj
  exact h.low_bar ho ht (h.before ho ha) hf K hk hj
end Chambers.Fence.Crowd
