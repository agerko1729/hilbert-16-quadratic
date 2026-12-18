import StallEnergy261
import Barriers261

/-! Positive energy graphs cannot grow faster on the side
with strictly greater force. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel.Energy
variable {F H J K : ℝ → ℝ} {b : ℝ}

structure Escape (F H : ℝ → ℝ) (b : ℝ) : Prop where
  pos : 0<b
  cont : ContinuousOn H (Icc 0 b)
  force : ContinuousOn F (Ioc 0 b)
  sign : ∀ x∈Icc 0 b, 0<H x
  rate : ∀ x∈Ioo 0 b, HasDerivAt (E H) (H x-F x) x

theorem Escape.less_at (s : Escape F H b) (t : Escape J K b)
    (he : H 0=K 0) (hd : ∀ x∈Ioc 0 b, J x≠F x) (hf : J b<F b) : H b<K b := by
  have hb : b∈Icc 0 b := right_mem_Icc.mpr s.pos.le
  have hall (x) (hx : x∈Ioc 0 b) : J x<F x := by
    by_contra! hh
    obtain ⟨y,hy,hy'⟩ := isPreconnected_Ioc.intermediate_value hx
      (show b∈Ioc 0 b from ⟨s.pos,le_rfl⟩) (s.force.sub t.force)
      (show 0∈Icc (F x-J x) (F b-J b) from ⟨sub_nonpos.mpr hh,(sub_pos.mpr hf).le⟩)
    exact hd _ hy (sub_eq_zero.mp hy').symm
  let u := fun x => E K x-E H x
  let c := fun x : ℝ => max 0 (min x b)
  have hc (x) : c x∈Icc 0 b := ⟨le_max_left _ _,max_le hb.1 (min_le_right _ _)⟩
  let a := fun x => 2/(K (c x)+H (c x))
  have hc' : Continuous c := by unfold c;fun_prop
  have hm : Continuous a := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have h₁ : ContinuousAt (K ∘ c) x := (t.cont.comp_continuous hc' hc).continuousAt
    have h₂ : ContinuousAt (H ∘ c) x := (s.cont.comp_continuous hc' hc).continuousAt
    exact continuousAt_const.div (h₁.add h₂) (add_pos (t.sign _ (hc _)) (s.sign _ (hc _))).ne'
  have hu : ContinuousOn u (Icc 0 b) :=
    ((t.cont.pow 2).div_const _).sub ((s.cont.pow 2).div_const _)
  have hv : Continuous (Barrier.scale a) := by
    exact continuous_iff_continuousAt.mpr fun x =>
      (hm.integral_hasStrictDerivAt 0 x).hasDerivAt.neg.exp.continuousAt
  have hmono : StrictMonoOn (fun x => Barrier.scale a x*u x) (Icc 0 b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hv.continuousOn.mul hu)
    rw [interior_Icc];intro x hx
    have hn := (add_pos (t.sign _ (Ioo_subset_Icc_self hx)) (s.sign _ (Ioo_subset_Icc_self hx))).ne'
    have hh : HasDerivAt u (a x*u x+(F x-J x)) x := by
      apply ((t.rate _ hx).fun_sub (s.rate _ hx)).congr_deriv
      unfold a c u E
      rw [min_eq_left hx.2.le,max_eq_right hx.1.le]
      field_simp;ring
    change 0<deriv (fun x => Barrier.scale a x*u x) x
    rw [(Barrier.weighted_rate hm hh).deriv]
    exact mul_pos (Barrier.scale_pos _ _) (sub_pos.mpr (hall x ⟨hx.1,hx.2.le⟩))
  have hh := hmono (left_mem_Icc.mpr s.pos.le) hb s.pos
  have hz : u 0=0 := by simp [u,E,he]
  change Barrier.scale a 0*u 0<Barrier.scale a b*u b at hh
  rw [hz,mul_zero] at hh
  exact (less (s.sign _ hb).le (t.sign _ hb).le).mp (sub_pos.mp
    ((mul_pos_iff_of_pos_left (Barrier.scale_pos _ _)).mp hh))
end Chambers.Wheel.Energy
