import CrowdPotential261

/-! The signed potential gives a genuine coordinate on
the entire open strip. It diverges on the infinite side. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
variable {w : Binest.Data} {x v : ℝ}
def shelfDepth (w : Binest.Data) := min 1 (w.A/2)
def shelfRate (w : Binest.Data) := w.A/2*(w.X-w.A)*(-w.Y-w.A)*w.q*w.B
def inverse (w : Binest.Data) (x : ℝ) := sInf {v | v∈Ioo 0 w.X ∧ profile w v=x}

namespace Roots
variable (h : Roots w)
include h
theorem shelfDepth : Crowd.shelfDepth w∈Ioo 0 w.A :=
  ⟨lt_min zero_lt_one (half_pos h.A),(min_le_right _ _).trans_lt (half_lt_self h.A)⟩
theorem speed : 0<shelfRate w :=
  mul_pos (mul_pos (mul_pos (mul_pos (half_pos h.A) (sub_pos.mpr h.ax)) (sub_pos.mpr (h.ax.trans h.xy))) h.lo) h.B

theorem diverge (hv : v∈Ioc 0 (Crowd.shelfDepth w)) : shelfRate w/v≤ -spring w v := by
  have h₁ : w.A/2≤w.A-v := by linarith only [hv.2.trans (min_le_right 1 (w.A/2))]
  have h₂ : v≤w.A := (hv.2.trans_lt h.shelfDepth.2).le
  have hp : power w v≤1 := Real.rpow_le_one hv.1.le (hv.2.trans (min_le_left _ _)) (sub_nonneg.mpr h.hi.le)
  have hd : w.q*w.B/v≤Crowd.density w v := by
    have hk := pow_le_pow_left₀ (power_pos w hv.1).le hp 2
    simp only [one_pow] at hk
    have hu := mul_le_of_le_one_right (div_pos (mul_pos h.lo h.B) hv.1).le hk
    apply (le_div_iff₀ (sq_pos_of_pos (power_pos w hv.1))).mpr
    rw [mul_add,mul_one,←mul_div_assoc]
    exact hu.trans (le_add_of_nonneg_left h.lo.le)
  have h₃ := h.ax
  have h₄ := h.ax.trans h.xy
  have he : shelfRate w/v=w.A/2*(w.X-w.A)*(-w.Y-w.A)*(w.q*w.B/v) := by unfold shelfRate;ring
  have he' : -spring w v=(w.A-v)*(w.X-v)*(-w.Y-v)*Crowd.density w v := by unfold spring Crowd.well;ring
  rw [he,he']
  have hA := h.A
  have hq := h.lo
  have hB := h.B
  have hy := hv.1
  have hv₁ := sub_nonneg.mpr h₂
  have hv₂ := sub_nonneg.mpr (h₂.trans h₃.le)
  have hv₃ := sub_nonneg.mpr (h₂.trans h₄.le)
  gcongr

theorem deep (x : ℝ) : ∃v∈Ioo 0 w.A,profile w v<x := by
  let a := Crowd.shelfDepth w
  let f := fun v=>energy w v+shelfRate w*Real.log v
  have hd (v : ℝ) (hv : v∈Ioc 0 a) : HasDerivAt f (spring w v+shelfRate w/v) v :=
    (h.energy_d hv.1).fun_add ((Real.hasDerivAt_log hv.1.ne').const_mul _)
  have hu : AntitoneOn f (Ioc 0 a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _) (fun _ hv=>(hd _ hv).continuousAt.continuousWithinAt)
      (fun _ hv=>(hd _ (interior_subset hv)).differentiableAt.differentiableWithinAt)
    intro v hv
    rw [(hd _ (interior_subset hv)).deriv]
    linarith only [h.diverge (interior_subset hv)]
  let y := min (Real.log a) ((f a-x^2-1)/shelfRate w)
  let v := Real.exp y
  have hv : v∈Ioc 0 a := ⟨Real.exp_pos _,(Real.exp_le_exp.mpr (min_le_left _ _)).trans_eq (Real.exp_log h.shelfDepth.1)⟩
  have ht : v<w.A := hv.2.trans_lt h.shelfDepth.2
  have hs : profile w v<0 := mul_neg_of_neg_of_pos (sub_neg.mpr ht) (h.size_pos ⟨hv.1,(ht.trans h.ax).le⟩)
  have hh := hu hv ⟨h.shelfDepth.1,le_rfl⟩ hv.2
  change f a≤energy w v+shelfRate w*Real.log (Real.exp y) at hh
  rw [Real.log_exp,←h.square ⟨hv.1,(ht.trans h.ax).le⟩] at hh
  have he : y*shelfRate w≤f a-x^2-1 := (le_div_iff₀ h.speed).mp (min_le_right _ _)
  exact ⟨v,⟨hv.1,ht⟩,by nlinarith only [hs,hh,he]⟩

theorem fills (hx : x<profile w w.X) : ∃v∈Ioo 0 w.X,profile w v=x := by
  obtain ⟨a,ha,hx'⟩ := h.deep x
  obtain ⟨v,hv,he⟩ := intermediate_value_Ioo (ha.2.trans h.ax).le
    (fun _ ht=>(h.profile_cont (ha.1.trans_le ht.1)).continuousWithinAt) ⟨hx',hx⟩
  exact ⟨v,⟨ha.1.trans hv.1,hv.2⟩,he⟩

theorem inverse_at (hv : v∈Ioo 0 w.X) : inverse w (profile w v)=v := by
  unfold inverse
  have he : {u | u∈Ioo 0 w.X ∧ profile w u=profile w v}={v} := by
    ext u
    exact ⟨fun hu=>h.increase.injOn (Ioo_subset_Ioc_self hu.1) (Ioo_subset_Ioc_self hv) hu.2,
      fun he=>by rw [mem_singleton_iff] at he;exact he.symm ▸ ⟨hv,rfl⟩⟩
  rw [he,csInf_singleton]
theorem inverse_spec (hx : x<profile w w.X) : inverse w x∈Ioo 0 w.X ∧ profile w (inverse w x)=x := by
  obtain ⟨v,hv,rfl⟩ := h.fills hx
  rw [h.inverse_at hv]; exact ⟨hv,rfl⟩
theorem short (hv : v∈Ioo 0 w.X) : profile w v<profile w w.X :=
  h.increase (Ioo_subset_Ioc_self hv) ⟨h.X,le_rfl⟩ hv.2
theorem inverse_mono : StrictMonoOn (inverse w) (Iio (profile w w.X)) := by
  intro x hx y hy hh
  obtain ⟨hu,he⟩ := h.inverse_spec hx
  obtain ⟨hv,hf⟩ := h.inverse_spec hy
  exact (h.increase.lt_iff_lt (Ioo_subset_Ioc_self hu) (Ioo_subset_Ioc_self hv)).mp (by rwa [he,hf])
theorem inverse_cont (hx : x<profile w w.X) : ContinuousAt (inverse w) x := by
  obtain ⟨hv,he⟩ := h.inverse_spec hx
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b,hb,hb'⟩ := exists_between (max_lt ha hv.1)
    have h₁ : b∈Ioo 0 w.X := ⟨(le_max_right _ _).trans_lt hb,hb'.trans hv.2⟩
    have hs := (h.increase (Ioo_subset_Ioc_self h₁) (Ioo_subset_Ioc_self hv) hb').trans_eq he
    filter_upwards [Ioi_mem_nhds hs,Iio_mem_nhds hx] with s ht hu
    exact ((le_max_left _ _).trans_lt hb).trans ((h.inverse_at h₁).symm.trans_lt (h.inverse_mono (h.short h₁) hu ht))
  intro a ha
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min ha hv.2)
  have h₁ : b∈Ioo 0 w.X := ⟨hv.1.trans hb,hb'.trans_le (min_le_right _ _)⟩
  have hs := he.symm.trans_lt (h.increase (Ioo_subset_Ioc_self hv) (Ioo_subset_Ioc_self h₁) hb)
  filter_upwards [Iio_mem_nhds hs,Iio_mem_nhds hx] with s ht hu
  exact ((h.inverse_mono hu (h.short h₁) ht).trans_eq (h.inverse_at h₁)).trans (hb'.trans_le (min_le_left _ _))
theorem inverse_d (hx : x<profile w w.X) : HasDerivAt (inverse w) (steep w (inverse w x))⁻¹ x :=
  HasDerivAt.of_local_left_inverse (h.inverse_cont hx) (h.profile_d (h.inverse_spec hx).1)
    (h.steep_pos (h.inverse_spec hx).1).ne' (by filter_upwards [Iio_mem_nhds hx] with y hy;exact (h.inverse_spec hy).2)
end Roots
end Chambers.Fence.Crowd
