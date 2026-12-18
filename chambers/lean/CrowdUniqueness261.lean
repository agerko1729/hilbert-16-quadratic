import CrowdMarch261
import WeakGlobal261
import OvalCapture261
/-! Compactness prevents the sudden appearance of other nests
near an isolated weak station, even in the presence of neutral orbits
around that station. The branch and compactness arguments follow
WeakGlobal261 and OvalCapture261. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Offset (Raw)
variable {f g : Coeff} {p : Raw} {m : Plane} {M : Matrix2} {u : Plane}

def Only (f : Coeff) (m : Plane) := ∀v,Tests.At f v → v=m

theorem Clear.only (h : Clear f m) : Only f m := by
  intro z hz
  by_contra he
  exact (h z he hz.zero (focal hz)).1 hz

theorem Only.only (h : Only f m) (z : Plane) (hz : vel f z=0) (hd : 0<det f z) (he : tr f z=0) : z=m :=
  h z ⟨hz,hd,.inl ((field_trace _ _).trans he)⟩

theorem Only.around (h : Only f m) (G : Set Plane) (hg : (field f).PeriodicOrbit G) :
    FourCycles.Surrounds G m := by
  obtain ⟨q,⟨hz,hd⟩,hh,_⟩ := FourCycles.periodic_orbit_mark hg
  rw [field_eval] at hz
  rw [field_trace,field_det] at hd
  have hu : Tests.At f q := ⟨hz,by linarith only [hd,sq_nonneg (tr f q)],.inr ⟨G,hg,hh⟩⟩
  exact h q hu ▸ hh

theorem Only.pull (k : Pushes M u f g) (h : Only g (act M m+u)) : Only f m := by
  intro v hv
  have := h _ (hv.push k)
  exact k.conjugacy.map.injective this

theorem Only.near_finite {p : Plane} (h : Only f p) (hi : ¬badInfinity f) (hs : SimpleZeros f) (hz : vel f p=0) : ∀ᶠ w : Coeff × Plane in 𝓝 (f,p),
    vel w.1 w.2 = 0 → tr w.1 w.2 ≠ 0 → ¬badFinite w.1 := by
  have hl := leading_of_good_infinity hi
  have hfin := Zeros.finite hl hs
  obtain ⟨b,hb,hbij⟩ := Zeros.exists_bijections hl hs
  have hk (q) (hq : q ∈ hfin.toFinset) : ∀ᶠ g in 𝓝 f,
      det g (b q g) ≠ 0 ∧ (0 < det g (b q g) → tr g (b q g) = 0 → q = p) := by
    have hz := hfin.mem_toFinset.mp hq
    have hh := hb q hz
    have ht : Tendsto (fun g => (g,b q g)) (𝓝 f) (𝓝 (f,q)) := by
      simpa only [id_eq,hh.start] using (continuousAt_id.prodMk hh.continuous).tendsto
    have ha := Zeros.det_continuous.continuousAt (x:=(f,q))
    have htr := Zeros.tr_continuous.continuousAt (x:=(f,q))
    rcases lt_or_gt_of_ne (hs q hz) with hd|hd
    · filter_upwards [ht.eventually (ha.eventually_lt_const hd)] with g hg
      exact ⟨hg.ne,fun h => (hg.not_ge h.le).elim⟩
    by_cases he : tr f q = 0
    · filter_upwards [ht.eventually (ha.eventually_const_lt hd)] with g hg
      exact ⟨hg.ne',fun _ _ => h.only _ hz hd he⟩
    filter_upwards [ht.eventually (ha.eventually_const_lt hd),ht.eventually (htr.eventually_ne he)]
      with g hg hg'
    exact ⟨hg.ne',fun _ h => (hg' h).elim⟩
  have hf := hbij.and ((Finset.eventually_all _).mpr hk)
  filter_upwards [(continuous_fst.tendsto (f,p)).eventually hf,(hb p hz).unique]
    with w hw he hp htrace
  rintro ⟨q,hq,hbad⟩
  obtain ⟨r,hr,rfl⟩ := hw.1.2.2 hq
  have hk := hw.2 _ (hfin.mem_toFinset.mpr hr)
  rcases hbad with hbad | ⟨hd,ht⟩
  · exact hk.1 hbad
  change tr w.1 (b r w.1) = 0 at ht
  rw [hk.2 hd ht,he hp] at ht
  exact htrace ht


theorem Only.downstairs (h : Only p.make m) (hs : SimpleZeros p.make) (hi : ¬badInfinity p.make)
    (hc : ¬circuit p.make) (hy : 0<m.2)  :
    ∀ᶠ g in 𝓝 p.make, ∀ k : Raw, k.make=g → ∀ u : Plane, u.2<0 → ¬Carries k u := by
  let S := {z : Space | 0<(affine z).2}
  have hm (z : Space) (hi : 0<z.2) (hp : 0<(affine z).2) : S ∈ 𝓝 z :=
    (Ridge.affine_cont hi).snd.preimage_mem_nhds (Ioi_mem_nhds hp)
  have hS (z : ℝ → Space) (T : ℝ) (hz : ClosedOrbit p.make z T) : ∃ t, S ∈ 𝓝 (z t) := by
    have hp := hz.projects
    have hh := side hp (h.around _ hp)
    have hr := (hh.resolve_right (fun e => hy.not_gt e.1)).2 _ (mem_range_self (0:ℝ))
    exact ⟨0,hm (z 0) (hz.interior 0) hr⟩
  have hW (z : Space) (hz : Limit.weak p.make z) : S ∈ 𝓝 z := by
    have he := (finite_zero hz.2.1.ne' hz.1.2).2
    have e := h.only _ he hz.2.2.1 hz.2.2.2
    exact hm _ hz.2.1 (by rw [e];exact hy)
  filter_upwards [Limit.simple_capture (W:=fun _ => S) hs hi hc hS hW]
    with g hg k ek u hu hh
  subst g
  obtain ⟨G,hG,hs⟩ := carries_iff.mp hh
  have hr := ((side hG hs).resolve_left (fun he => hu.not_gt he.1)).2
  obtain ⟨z,T,hz,he⟩ := Lift.of_periodic hG
  have hn (t : ℝ) : z t ∉ S := (hr _ (Wheel.lift_eq he ▸ mem_range_self t)).not_gt
  rcases hg z T hz with ⟨t,ht⟩|⟨_,_,ht⟩
  · exact hn t ht
  exact hn 0 (ht (mem_range_self 0))
end Chambers.Fence.Crowd
