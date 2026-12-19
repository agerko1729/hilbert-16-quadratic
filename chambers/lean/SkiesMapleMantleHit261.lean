import SkiesMapleMantleCap261
import AscendRoofHit261

/-! A trajectory in a strict lower comparison region
cannot tend to either of its two infinity equilibria.
Use independent logarithmic weights at the two ends. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Mantle
open FourCycles (Params)
variable {p : Params} (u : Mantle p) {v : Space} {z : ℝ → Space}

theorem grows (hv : v=west ∨ 0<u.limitRate 2 v) : ∃ n, 2<n ∧ 0<u.limitRate n v := by
  rcases hv with rfl|ht
  · have hq := u.region.left
    refine ⟨3+1/p.q,by linarith [one_div_pos.mpr hq],?_⟩
    simp [limitRate,radial,hom,model,west]
    field_simp
    nlinarith only [hq,sq_pos_of_pos hq]
  have hc : Continuous (fun n => u.limitRate n v) := by unfold limitRate;fun_prop
  exact (eventually_mem_nhdsWithin.and
    ((hc.continuousAt.eventually_mem (Ioi_mem_nhds ht)).filter_mono
      (show 𝓝[>] (2:ℝ)≤𝓝 2 from nhdsWithin_le_nhds))).exists

theorem finite_point (hf : (Limit.fixed (model p)).Finite) (hz : Trajectory (model p) z)
    (hs : ∀ᶠ t in atTop, z t∈u.inside) : ∃ v∈Limit.omega z, 0<v.2 := by
  by_contra! hn
  have he : ∀ v∈Limit.omega z, v.2=0 := fun v hv =>
    le_antisymm (hn v hv) (Limit.in_disk hz.solution hv).2
  obtain ⟨a,ha,hz',ht⟩ := Limit.end_eq hz.solution (Limit.equator_end hz.solution hf he)
  have hw : a.2=0 := he _ ht.mapClusterPt
  have hm := mem_closure_of_tendsto ht hs
  obtain ⟨n,hn,hpos⟩ := u.grows (u.fixed_cap hm hw ha hz')
  have hd := u.boundary_rate (n:=n) ht hw (u.limit_cap hm hw).1 (hs.mono fun _ h => ⟨h.1,h.2.1⟩)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hs.and (hd.eventually (Ioi_mem_nhds hpos)))
  have hr (s : ℝ) (hs : T≤s) := u.log_rate hz n s (hT _ hs).1.1 (hT _ hs).1.2.1 (hT _ hs).1.2.2
  have hh : MonotoneOn (u.barrier n ∘ z) (Ici T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) (fun s h => (hr s h).continuousAt.continuousWithinAt)
      (fun s h => (hr s (interior_subset h)).differentiableAt.differentiableWithinAt)
    intro s hs
    have h := interior_subset hs
    rw [(hr s h).deriv]
    exact (hT s h).2.le.trans (u.le_rate (hT s h).1)
  have hstay : ∀ᶠ t in atTop,z t∈u.level n (u.barrier n (z T)) :=
    (eventually_ge_atTop T).mono fun t ht => ⟨hz.mem _,(hT _ ht).1,hh (show T≤T from le_rfl) ht ht⟩
  exact (u.away hn (mem_closure_of_tendsto ht hstay)).1.ne' hw

end Chambers.Bautin.Sky.Mantle

/-! A nonstationary motion in a lower comparison
region makes arbitrarily late excursions to both sides
of the source ordinate. -/
open Set Filter
open scoped Topology

namespace Chambers.Ascend.Dune
open FourCycles Confinement
open Bautin (model)
open Bautin.Sky (Mantle)
variable {p : Params} {m : Plane} {z : ℝ → Space} {x : ℝ}

namespace Bay
variable (h : Bay p m)
def mantle (_h : Bay p m) (u : Mantle p) := u.path m.2-m.1
theorem mantle_at (u : Mantle p) (x : ℝ) : launch m x∈u.sector ↔ x<h.mantle u := by
  change 0<(launch m x).2 ∧ 0<u.span (launch m x) ↔ _
  have he : (launch m x).2=m.2 := by simp [launch]
  rw [u.span_eq _ (he.symm ▸ h.upper),he,mul_pos_iff_of_pos_right h.upper]
  simp only [h.upper,true_and,mantle]
  change 0<u.path m.2-(m.1+x) ↔ _
  constructor <;> intro hh <;> linarith only [hh]


theorem mantle_stay (hz : Trajectory (model p) z) (hw : 0<(z 0).2)
    (u : Mantle p) (hx : x≤h.mantle u) (h₀ : affine (z 0)=launch m x) :
    ∀ t, 0<t → z t∈u.inside := by
  intro t ht
  rcases hx.lt_or_eq with e|e
  · exact u.remains hz ⟨hw,h₀.symm ▸ (h.mantle_at u _).mpr e⟩ ht.le
  have hy : 0<(affine (z 0)).2 := by rw [h₀];simpa [launch] using h.upper
  have he : u.span (affine (z 0))=0 := by
    rw [u.span_eq _ hy,h₀,e]
    simp [launch,mantle]
  have hd := u.span_rate hz 0 hw hy
  have hu := eventually_nhdsWithin_sign_eq_of_deriv_pos
    (show 0<deriv (fun t => u.span (affine (z t))) 0 by
      rw [hd.deriv,he,mul_zero,zero_sub]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos hw hy) (u.neg hy))) he
  have hh := (hz.affine_rate hw.ne').continuousAt.snd.eventually_mem (Ioi_mem_nhds hy)
  obtain ⟨a,ha,hh,hu⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), r∈Ioo 0 t from Ioo_mem_nhdsGT ht).and
    ((hh.and hu).filter_mono nhdsWithin_le_nhds)).exists
  exact u.remains hz ⟨hz.height_pos hw a,hh,sign_eq_one_iff.mp (hu.trans (sign_pos (sub_pos.mpr ha.1)))⟩ ha.2.le

end Bay
end Chambers.Ascend.Dune
