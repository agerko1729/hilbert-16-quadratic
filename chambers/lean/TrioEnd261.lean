import TrioDeep261

/-! If two secants straddle the sole real direction, raising the
off-axis mark ends the strict straddling at a finite ordinate. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine
open Duet (L R)
variable (a : Pair) {y : ℝ}
def angles (y : ℝ) := ang (a.form 0) (a.point y-L) * ang (a.form 0) (a.point y-R)

theorem angles_eq (y e : ℝ) : a.angles y =
    ang (a.form e) (a.point y-L)*ang (a.form e) (a.point y-R) := by
  simp [angles,ang,hom,form]

theorem angles_cont : Continuous a.angles := by unfold angles ang hom point; fun_prop

theorem eventually_same (hc : a.cross ≠ 0) (hm : a.μ ≠ 0) (hy : 0 < y) :
    ∃ t, y < t ∧ 0 < a.angles t := by
  let F := fun s : ℝ => ang (a.form 0) (a.μ+s*(a.ρ+1),1)*ang (a.form 0) (a.μ+s*(a.ρ-1),1)
  have he : F 0 = (a.μ*a.cross)^2 := by simp [F,form,ang,hom,cross]; ring
  have hh : 0 < F 0 := he.symm ▸ sq_pos_of_ne_zero (mul_ne_zero hm hc)
  have hF : Continuous F := by unfold F ang hom; fun_prop
  have ht : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < F s ∧ s ∈ Ioo 0 y⁻¹ :=
    ((hF.continuousAt.eventually (lt_mem_nhds hh)).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT (inv_pos.mpr hy))
  obtain ⟨s,hs,hs',hs''⟩ := ht.exists
  have hu : a.angles s⁻¹ = (s⁻¹)^6 * F s := by
    have hu (i : ℝ) : ang (a.form 0) (a.point s⁻¹-(i,0)) =
        (s⁻¹)^3*ang (a.form 0) (a.μ+s*(a.ρ-i),1) := by
      simp [point,ang,hom]; field_simp; ring
    unfold angles F L R
    rw [hu,hu,sub_neg_eq_add]; ring
  refine ⟨s⁻¹,?_,hu.symm ▸ mul_pos (pow_pos (inv_pos.mpr hs') _) hs⟩
  exact (lt_inv_comm₀ hy hs').2 hs''

theorem end_between (h : a.Good) (hm : a.μ ≠ 0) (hy : a.Deep y) (ha : a.angles y < 0) :
    ∃ t, y < t ∧ a.angles t = 0 ∧ ∀ u ∈ Icc y t, a.angles u ≤ 0 := by
  obtain ⟨t,ht,hq⟩ := a.eventually_same (a.cross_neg h hy.2).ne hm hy.1
  have hc := a.angles_cont
  let S := Icc y t ∩ a.angles ⁻¹' {0}
  have hk : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc ht.le hc.continuousOn ⟨ha.le,hq.le⟩
  obtain ⟨w,⟨hw,hw'⟩,hw''⟩ := hk.exists_isLeast ⟨v,hv,he⟩
  change a.angles w = 0 at hw'
  refine ⟨w,hw.1.lt_of_ne (fun h => ha.ne (h.symm ▸ hw')),hw',?_⟩
  intro u hu
  by_contra! hh
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc hu.1 hc.continuousOn ⟨ha.le,hh.le⟩
  have ht := hw'' ⟨⟨hz.1,hz.2.trans (hu.2.trans hw.2)⟩,he⟩
  rw [le_antisymm hu.2 (ht.trans hz.2),hw'] at hh
  exact hh.false

end Chambers.Twin.Pair
