import DuplexLift261

/-! Extend the outer sign criterion to arbitrary sheared
rectangular charts, allowing multiple returns. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Parity
open Offset (Raw)
variable {p : Raw} {m n : Plane} {x : ℝ}

theorem shear_zero_iff (p : Raw) (s : ℝ) (m : Plane) :
    vel (shear p s).make m=0 ↔ vel p.make m=0 := by
  have he : vel (shear p s).make m=((vel p.make m).1+s*(vel p.make m).2,(vel p.make m).2) := by
    ext <;> simp [vel,hom,Raw.make,shear] <;> ring
  rw [he]
  constructor
  · intro h
    have h₁ := congrArg Prod.fst h
    have h₂ : (vel p.make m).2=0 := congrArg Prod.snd h
    exact Prod.ext (by simpa [h₂] using h₁) h₂
  intro h;rw [h];simp

theorem shear_det (p : Raw) (s : ℝ) (m : Plane) : det (shear p s).make m=det p.make m := by
  simp [det,Raw.make,shear];ring
theorem shear_trace (p : Raw) (s : ℝ) (m : Plane) : tr (shear p s).make m=tr p.make m+s*m.2 := by
  simp [tr,Raw.make,shear];ring

theorem sheared (h : Ends p m n) (ht : x∈Icc (-p.B) 0) : Ends (shear p x) m n := by
  have hg : (p.B+x)^2+4*(1-p.q)*p.C<0 := by
    linarith only [h.gap,pow_le_pow_left₀ (show 0≤p.B+x by linarith only [ht.1])
      (show p.B+x≤p.B by linarith only [ht.2]) 2]
  exact ⟨⟨h.lo,h.hi,hg,h.offset⟩,h.high,h.low,(shear_zero_iff _ _ _).mpr h.top,(shear_zero_iff _ _ _).mpr h.bot,
    (shear_det _ _ _).symm ▸ h.dm,(shear_det _ _ _).symm ▸ h.dn,fun z hz => h.list z ((shear_zero_iff _ _ _).mp hz)⟩

theorem raw_even (h : Ends p m n) (hb : 0<p.B) (ht : tr p.make m<0) : ¬Odd p.make m := by
  let S := Icc (-p.B) 0
  have hm (y : ℝ) (hy : y∈S) : tr (shear p y).make m<0 := by
    rw [shear_trace];exact add_neg_of_neg_of_nonpos ht (mul_nonpos_of_nonpos_of_nonneg hy.2 h.high.le)
  let : PreconnectedSpace S := Subtype.preconnectedSpace isPreconnected_Icc
  have hc : Continuous (fun y : ℝ => (shear p y).make) := by unfold shear Raw.make;fun_prop
  have hh : IsLocallyConstant (fun z : S => Odd (shear p z.val).make m) := by
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro z
    have hr := stable (sheared h z.2) (hm z.val z.2)
    filter_upwards [((hc.comp continuous_subtype_val).tendsto z).eventually hr] with a ha
    exact propext (ha (sheared h a.2).top)
  intro ho
  have h₀ : -p.B<0 := neg_neg_of_pos hb
  have hl (x : ℝ) (hx : x∈S) : Carries (shear p x) m := by
    have he := hh.apply_eq_of_preconnectedSpace ⟨0,right_mem_Icc.mpr h₀.le⟩ ⟨x,hx⟩
    change Odd (shear p 0).make m=Odd (shear p x).make m at he
    rw [shear_zero] at he
    exact (carries (sheared h hx)).mpr ((iff_of_eq he).mp ho).live
  have hx : -p.B∈S := left_mem_Icc.mpr h₀.le
  have hd : 0<p.d := (sheared h hx).toOval.damping (by simp [shear]) h.high (hl _ hx)
  have hy : 0<n.1 := by
    have he := congrArg Prod.snd h.bot
    simp [vel,hom,Raw.make] at he
    exact pos_of_mul_neg_left (show n.1*n.2<0 by linarith only [he,h.offset]) h.low.le
  have ht' : 0<tr (shear p (-p.B)).make n := by
    simp [tr,shear,Raw.make];linarith only [hy,hd,mul_pos h.lo hy]
  have hv : Continuous (fun y : ℝ => tr (shear p y).make n) := by simp only [shear_trace];fun_prop
  obtain ⟨x,hx,hx'⟩ := ((show ∀ᶠ x in 𝓝[>] (-p.B),x∈Ioo (-p.B) 0 from Ioo_mem_nhdsGT h₀).and
    ((hv.continuousAt.eventually_mem (Ioi_mem_nhds ht')).filter_mono nhdsWithin_le_nhds)).exists
  have hx'' : x∈S := Ioo_subset_Icc_self hx
  exact (sheared h hx'').absent (show 0<p.B+x by linarith only [hx.1]) (hm _ hx'') hx'.le (hl _ hx'')
end Chambers.Fence.Parity

namespace Chambers.Fence.Port
open FourCycles (Params)
open FourCycles.Confinement (HasRay)
open Two (model σ)
variable {p : Params} {m : Plane} {L R : ℝ}
theorem Strong.of_positive (h : Strong p m) (hlr : L<R)
    (hr : ∀x∈Icc L R,HasRay p.field m x) (hl : σ p m L<0) (hu : 0<σ p m R) : Alive p := by
  by_contra hn
  obtain ⟨n,he,_⟩ := h.ends
  have hc : ContinuousOn (σ p m) (Icc L R) := fun x hx =>
    (((hr x hx).regular h.zero).1.sub analyticAt_id).continuousAt.continuousWithinAt
  obtain ⟨u,hv,hw⟩ := intermediate_value_Ioo hlr.le hc ⟨hl,hu⟩
  have hh : Parity.hits (model p) m ⊆ Ioo L R := by
    change Ascend.hits (field (model p)) m ⊆ _
    rw [Two.spec]
    intro x hx
    rw [impossible h hn _ _ ⟨h.zero,h.high,hx.1,sub_eq_zero.mp hx.2⟩
      ⟨h.zero,h.high,hr _ (Ioo_subset_Icc_self hv),sub_eq_zero.mp hw⟩]
    exact hv
  exact Parity.raw_even he zero_lt_one h.cold ⟨L,R,⟨he.top,hlr,hl,hr,hh⟩,hu⟩
end Chambers.Fence.Port