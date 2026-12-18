import WheelBias261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {g : Coeff} {d : ℝ} {K : Set Plane} {z : ℝ → Space} {a b t : ℝ}
namespace Guard
variable (h : Guard g K) (hz : Trajectory (bias g d) z)
include h hz

theorem barrier (hw : 0 < (z t).2) (he : affine (z t) ∈ rim K) :
    ∃ v : ℝ → ℝ, ∃ r > (0:ℝ), v t=0 ∧ deriv v t = r*d ∧
      ∀ᶠ u in 𝓝 t, affine (z u) ∈ closure (inner K) → v u ≤ 0 := by
  by_cases hm : vel g (affine (z t))=0
  · let f := bias g d
    let x := affine (z t)
    have hr := h.toRotor.biased d
    have hs : spin f x=0 := by rw [bias_spin,spin,hm]; simp [wedge]
    have hv : vel f x = d • x := by rw [bias_vel,hm,zero_add]
    have ht := (spin_d hr hz hw hs hv).neg
    refine ⟨fun u => -spin f (affine (z u)),(z t).2*initial f x,
      mul_pos hw (hr.rot _ (h.nonzero he.1)),neg_eq_zero.mpr hs,?_,?_⟩
    · apply ht.deriv.trans
      unfold f x; ring
    exact Eventually.of_forall fun u hu => neg_nonpos.mpr ((bias_spin g d _).symm ▸ h.closed_spin hu)
  obtain ⟨B,hB⟩ := h.patched hw he hm
  obtain ⟨hs,hd⟩ := B.bias_deriv h hz hB he
  refine ⟨B.gap h z,(z t).2*B.X (affine (z t)),mul_pos hw hB.2.1,hs,hd,?_⟩
  filter_upwards [B.patch_open h hz hB] with u hu hx
  rcases h.closure_cases hx with hh|hh
  · exact sub_nonpos.mpr ((B.inside h hu.2.1).mp hh).le
  exact sub_nonpos.mpr ((B.is_rim h hu.2.1).mp hh).le

theorem past (hd : d<0) (hw : 0 < (z t).2) (he : affine (z t) ∈ rim K) :
    ∀ᶠ u in 𝓝[<] t, affine (z u) ∉ closure (inner K) := by
  obtain ⟨v,r,hr,hv,ht,hu⟩ := h.barrier hz hw he
  have ha := eventually_nhdsWithin_sign_eq_of_deriv_neg
    (ht.trans_lt (mul_neg_of_pos_of_neg hr hd)) hv
  filter_upwards [ha.filter_mono nhdsWithin_le_nhds,hu.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u ha hu hh hx
  rw [sign_pos (sub_pos.mpr (show u<t from hh))] at ha
  exact (sign_eq_one_iff.mp ha).not_ge (hu hx)

theorem future (hd : 0<d) (hw : 0 < (z t).2) (he : affine (z t) ∈ rim K) :
    ∀ᶠ u in 𝓝[>] t, affine (z u) ∉ closure (inner K) := by
  obtain ⟨v,r,hr,hv,ht,hu⟩ := h.barrier hz hw he
  have ha := Ridge.rising hv (ht.symm ▸ mul_pos hr hd)
  filter_upwards [ha,hu.filter_mono nhdsWithin_le_nhds] with u ha hu hx
  exact ha.not_ge (hu hx)

end Guard
end Chambers.Wheel
