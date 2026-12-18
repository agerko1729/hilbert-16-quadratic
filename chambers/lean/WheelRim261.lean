import WheelGuard261

/-! Nonnegative angular speed excludes radial discontinuities
of the innermost crossing. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f : Coeff} {K : Set Plane} {v w : Plane} {s : ℝ}

def ratio (v w : Plane) := (v.1*w.1+v.2*w.2)/Affine.sq v

theorem ratio_cont {v w : Plane} (hv : v ≠ 0) :
    ContinuousAt (fun p : Plane × Plane => ratio p.1 p.2) (v,w) := by
  have h₀ : Affine.sq v ≠ 0 := (sq_pos hv).ne'
  have hc : Continuous (fun p : Plane × Plane => Affine.sq p.1) := by unfold Affine.sq; fun_prop
  exact (show Continuous (fun p : Plane × Plane => p.1.1*p.2.1+p.1.2*p.2.2) by
    fun_prop).continuousAt.div hc.continuousAt h₀

theorem ratio_scale (hv : v ≠ 0) (s : ℝ) : ratio v (s • v) = s := by
  unfold ratio
  apply (div_eq_iff (sq_pos hv).ne').mpr
  simp [Affine.sq]
  ring

theorem ratio_eq (hv : v ≠ 0) (he : wedge v w = 0) : w = ratio v w • v := by
  obtain ⟨s,rfl⟩ := Equator.proportional hv he
  rw [ratio_scale hv]

theorem slide {x : ℝ → Plane} (hc : Continuous x) (hv : v ≠ 0)
    (hs : s ∈ Ioo 0 1) (hx : x 0 = s • v) (hd : 0 < deriv (fun t => wedge v (x t)) 0) :
    ∀ᶠ w in 𝓝 v, ∃ t r : ℝ, r ∈ Ioo 0 1 ∧ x t = r • w := by
  have he : wedge v (x 0) = 0 := by rw [hx,wedge_scale₂,wedge_fixed,mul_zero]
  have hpos := rising_sign hd he
  have hr : ratio v (x 0) ∈ Ioo 0 1 := by rw [hx,ratio_scale hv]; exact hs
  have hcr : ContinuousAt (fun p : Plane × ℝ => ratio p.1 (x p.2)) (v,0) :=
    (ratio_cont hv).comp (f:=fun p : Plane × ℝ => (p.1,x p.2)) (x:=(v,0))
      (continuousAt_fst.prodMk (hc.continuousAt.comp continuousAt_snd))
  obtain ⟨A,hA,B,hB,h⟩ := mem_nhds_prod_iff.mp (hcr.preimage_mem_nhds (isOpen_Ioo.mem_nhds hr))
  obtain ⟨a,b,hab,hb⟩ := mem_nhds_iff_exists_Ioo_subset.mp hB
  obtain ⟨c,hc₁,hc₂⟩ := (hpos.2.and (show ∀ᶠ t in 𝓝[<] (0:ℝ), t ∈ Ioo a 0 from
    Ioo_mem_nhdsLT hab.1)).exists
  obtain ⟨d,hd₁,hd₂⟩ := (hpos.1.and (show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 b from
    Ioo_mem_nhdsGT hab.2)).exists
  have hu (t) : Continuous (fun w => wedge w (x t)) := by unfold wedge; fun_prop
  filter_upwards [hA,eventually_ne_nhds hv,(hu c).continuousAt.eventually_lt continuousAt_const hc₁,
    continuousAt_const.eventually_lt (hu d).continuousAt hd₁] with w hw hw₀ hw₁ hw₂
  obtain ⟨t,ht,he'⟩ := intermediate_value_Icc (hc₂.2.le.trans hd₂.1.le)
    ((wedge_cont w).comp hc).continuousOn ⟨hw₁.le,hw₂.le⟩
  exact ⟨t,ratio w (x t),h (show (w,t) ∈ A ×ˢ B from
    ⟨hw,hb ⟨hc₂.1.trans_le ht.1,ht.2.trans_lt hd₂.2⟩⟩),ratio_eq hw₀ he'⟩

namespace Guard
variable (h : Guard f K)
include h

theorem closed_spin (hv : v ∈ closure (inner K)) : 0 ≤ spin f v := by
  refine closure_minimal ?_ (isClosed_le continuous_const (spin_cont f)) hv
  intro p hp
  by_cases he : p = 0
  · simp [spin,wedge,he]
  exact (h.positive hp he).le

theorem clear_open_chord (hv : v ∈ closure (inner K)) (hs : s ∈ Ico 0 1) : s • v ∉ K := by
  intro hp
  have hn := h.nonzero hp
  have hv' : v ≠ 0 := by intro he; simp [he] at hn
  have hs' : 0 < s := lt_of_le_of_ne hs.1 (by rintro rfl; simp at hn)
  have hd := h.toRotor.inner hv' (h.closed_spin hv) ⟨hs',hs.2⟩
  obtain ⟨z,hz,hw,hz₀,he⟩ := h.through _ hp (spin_move hd)
  let x := affine ∘ z
  have hc : Continuous x := continuous_iff_continuousAt.mpr
    (fun t => (hz.affine_rate (hz.height_pos hw t).ne').continuousAt)
  have hD : 0 < deriv (fun t => wedge v (x t)) 0 := by
    have hd' := (line_d v (hz.affine_rate hw.ne')).deriv
    change deriv (fun t => wedge v (x t)) 0 = _ at hd'
    rw [hd',wedge_scale₂,hz₀]
    rw [spin,wedge_scale₁] at hd
    exact mul_pos hw (pos_of_mul_pos_right hd hs'.le)
  obtain ⟨w,⟨t,r,hr,hx⟩,hwi⟩ :=
    mem_closure_iff_nhds.mp hv _ (slide hc hv' ⟨hs',hs.2⟩ hz₀ hD)
  exact hwi r ⟨hr.1.le,hr.2.le⟩ (hx ▸ he t)

theorem closure_cases (hv : v ∈ closure (inner K)) : v ∈ inner K ∨ v ∈ rim K := by
  by_cases hn : v ∈ K
  · exact .inr ⟨hn,fun _ hs => h.clear_open_chord hv hs⟩
  left
  intro r hr
  rcases hr.2.eq_or_lt with he|he
  · simpa [he] using hn
  exact h.clear_open_chord hv ⟨hr.1,he⟩

omit h in
theorem rim_closure (hv : v ∈ rim K) : v ∈ closure (inner K) := by
  have hc : Continuous (fun s : ℝ => s • v) := by fun_prop
  have h₀ : (1:ℝ) ∈ closure (Ico 0 1) := by rw [closure_Ico zero_ne_one]; simp
  have hm : (fun s : ℝ => s • v) '' Ico 0 1 ⊆ inner K := by
    rintro _ ⟨s,hs,rfl⟩; exact rim_inner hv hs
  simpa using closure_mono hm (mem_closure_image hc.continuousAt h₀)

theorem compact_rim : IsCompact (rim K) := by
  have he : rim K = K ∩ closure (inner K) := by
    ext v
    exact ⟨fun hp => ⟨hp.1,rim_closure hp⟩,fun hp => ⟨hp.1,fun _ hs => h.clear_open_chord hp.2 hs⟩⟩
  rw [he]
  exact h.finiteSize.inter_right isClosed_closure

theorem compact_inner : IsCompact (closure (inner K)) := by
  have hc : Continuous (fun p : ℝ × Plane => p.1 • p.2) := by fun_prop
  let S := (fun p : ℝ × Plane => p.1 • p.2) '' (Icc 0 1 ×ˢ K)
  have hS : IsCompact S := (isCompact_Icc.prod h.finiteSize).image hc
  apply hS.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hS.isClosed
  intro p hp
  by_cases he : p=0
  · obtain ⟨s,hs,hq⟩ := h.point (p:=(1,0)) (by simp)
    exact ⟨(0,s • (1,0)),⟨by simp,hq.1⟩,by simp [he]⟩
  obtain ⟨s,hs,hq⟩ := h.point he
  have hh : 1 < s := lt_of_not_ge fun hn => hp s ⟨hs.le,hn⟩ hq.1
  exact ⟨(s⁻¹,s • p),⟨⟨(inv_pos.mpr hs).le,inv_le_one_of_one_le₀ hh.le⟩,hq.1⟩,
    inv_smul_smul₀ hs.ne' p⟩

end Guard
end Chambers.Wheel
