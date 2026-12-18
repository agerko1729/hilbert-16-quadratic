import GlideVertex261
import BoundaryRepulsion261

/-! Comparison on the swept region, with a seed chosen to
avoid the later vertices. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Lift Limit
variable {f g : Coeff} {z : ℝ → Space} {s t : ℝ} {K : Set Plane} {v p : Plane}

def Within (f g : Coeff) (K : Set Plane) :=
  ∀ q ∈ K ∪ inner K, 0 ≤ wedge (vel g q) (vel f q)

theorem Sweep.trap_within (h : Sweep g K) (hf : Rotor f) (hin : Within f g K)
    (hk : Avoid g z)
    (hz : Trajectory f z)
    (hw : 0 < (z s).2) (hp : affine (z s) ∈ inner K) (hst : s ≤ t) :
    affine (z t) ∈ inner K := by
  by_contra ht
  let T := Icc s t ∩ ((affine ∘ z) ⁻¹' (inner K)ᶜ)
  have hc := affine_cont hz hw
  have hT : IsCompact T := isCompact_Icc.inter_right ((inner_open h.closed).isClosed_compl.preimage hc)
  obtain ⟨v,⟨hv,he⟩,hm⟩ := hT.exists_isLeast ⟨t,⟨hst,le_rfl⟩,ht⟩
  have hs : s < v := lt_of_le_of_ne hv.1 (by rintro rfl; exact he hp)
  have hprior (u : ℝ) (hu : u ∈ Ico s v) : affine (z u) ∈ inner K := by
    by_contra ht
    exact hu.2.not_ge (hm ⟨⟨hu.1,hu.2.le.trans hv.2⟩,ht⟩)
  have hj : affine (z v) ∈ closure (inner K) := by
    apply isClosed_closure.mem_of_tendsto ((hc.tendsto v).mono_left (nhdsWithin_le_nhds (s:=Iio v)))
    filter_upwards [Ioo_mem_nhdsLT hs] with u hu
    exact subset_closure (hprior _ ⟨hu.1.le,hu.2⟩)
  have hd := (h.closure_cases hj).resolve_left he
  have hw' := hz.height_pos hw v
  let B : Face := ⟨affine (z v),h.nonzero hd.1⟩
  have hm : vel g (affine (z v)) ≠ 0 := hk v
  exact B.no_contact hf h.toRotor (fun q hq => hin q (.inl hq)) hz hw' rfl (h.moving hd.1 hm) (h.through _ hd.1 hm) hs hprior

theorem Sweep.up_within (h : Sweep g K) (hf : Rotor f) (hin : Within f g K)
    (hz : Trajectory f z) (hw : 0 < (z t).2) (hp : affine (z t) ∈ inner K)
    (he : spin f (affine (z t)) = 0) :
    0 < deriv (fun u => spin f (affine (z u))) t := by
  have hmov := hz.affine_moving hw.ne'
  have hn : affine (z t) ≠ 0 := fun he => hmov (he.symm ▸ hf.base)
  have hg := h.positive hp hn
  obtain ⟨r,hr⟩ := Equator.proportional hn he
  have hv : r ≠ 0 := by rintro rfl; exact hmov (by simpa using hr)
  have ht := hin (affine (z t)) (.inr hp)
  rw [hr,wedge_scale₂,wedge_flip] at ht
  have hk : r < 0 := by
    rcases lt_or_gt_of_ne hv with hk|hk
    · exact hk
    exact ((mul_neg_of_pos_of_neg hk (neg_neg_of_pos hg)).not_ge ht).elim
  rw [(spin_d hf hz hw he hr).deriv]
  exact neg_pos.mpr (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hw hk) (hf.rot _ hn))

theorem Sweep.rotates_within (h : Sweep g K) (hf : Rotor f) (hin : Within f g K)
    (hk : Avoid g z)
    (hz : Trajectory f z)
    (hw : 0 < (z s).2) (hp : affine (z s) ∈ inner K)
    (ha : 0 < spin f (affine (z s))) (hst : s ≤ t) :
    0 < spin f (affine (z t)) := by
  rcases hst.eq_or_lt with rfl|hst
  · exact ha
  let A := fun u => spin f (affine (z u))
  have hd : Differentiable ℝ A := by
    have hh : Differentiable ℝ (spin f) := by unfold spin vel hom wedge; fun_prop
    intro u; exact hh.differentiableAt.comp u (hz.affine_rate (hz.height_pos hw u).ne').differentiableAt
  apply FourCycles.Excursion.upcross (f:=A) hst (fun t _ => hd t) _ ha.le
  intro u hu he
  exact h.up_within hf hin hz (hz.height_pos hw u) (h.trap_within hf hin hk hz hw hp hu.1) he

theorem Sweep.choose_seed (h : Sweep g K) (hf : Rotor f) (hs : (zeros g).Finite) :
    ∃ z, Trajectory f z ∧ 0 < (z 0).2 ∧ affine (z 0) ∈ inner K ∧
      0 < spin f (affine (z 0)) ∧ Avoid g z := by
  obtain ⟨v,hv,ha⟩ := has_root f
  have hc : Continuous (fun t : ℝ => t • v) := by fun_prop
  have he : ∀ᶠ t in 𝓝 (0:ℝ), t • v ∈ inner K :=
    hc.continuousAt.preimage_mem_nhds ((inner_open h.closed).mem_nhds (by simpa using h.origin))
  obtain ⟨a,s,⟨ha',hs'⟩,hk⟩ := mem_nhds_iff_exists_Ioo_subset.mp he
  have hcnt := hs.countable.biUnion (fun p _ => hit_countable hf hv ha p)
  have hn : ¬Ioo 0 s ⊆ ⋃ p ∈ zeros g, Hit f v p := by
    intro he
    have hc := (hcnt.mono he).measure_zero MeasureTheory.volume
    rw [Real.volume_Ioo,sub_zero] at hc
    exact (ENNReal.ofReal_pos.mpr hs').ne' hc
  obtain ⟨r,hr,hh⟩ := not_subset.mp hn
  let p := r • v
  have hj : p ∈ inner K := hk ⟨ha'.trans hr.1,hr.2⟩
  have hp : 0 < spin f p := by
    unfold p
    rw [hf.scale,ha,mul_zero,add_zero]
    exact mul_pos (sq_pos_of_pos hr.1) (hf.rot _ hv)
  obtain ⟨z,hz,hz'⟩ := Solution.complete f (up_disk p)
  have hw : 0 < (z 0).2 := by rw [hz]; exact up_pos _
  have he : affine (z 0) = p := by rw [hz,affine_up]
  have hm : compact f (z 0) ≠ 0 := by
    intro ht
    have hv := (finite_zero hw.ne' ht).2
    rw [he] at hv
    exact spin_move hp hv
  have hT := hz'.trajectory hm
  refine ⟨z,hT,hw,he.symm ▸ hj,he.symm ▸ hp,?_⟩
  intro t ht
  apply hh
  refine mem_iUnion₂.mpr ⟨_,ht,hr.1.ne',z,t,hT,hz,?_⟩
  exact (up_affine (hT.mem _) (hT.height_pos hw _)).symm

end Chambers.Wheel

