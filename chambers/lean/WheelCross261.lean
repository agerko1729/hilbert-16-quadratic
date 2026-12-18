import WheelBiasTrap261

/-! Strict field comparison at the first point of a radial guard.
At a stationary vertex the outward motion can be tested by the
vanishing angular velocity of the guard field itself. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f g : Coeff} {K : Set Plane} {z : ℝ → Space} {a b t : ℝ}

theorem Face.turn_identity (B : Face) (hf : Rotor f) (hg : Rotor g) (r x : ℝ) :
    determinant B.N*wedge (vel g (B.point r x)) (vel f (B.point r x)) =
    x^2*(B.growth g x r*B.angular f x r-B.growth f x r*B.angular g x r) := by
  rw [←act_wedge,←B.speed,←B.speed,B.point_frame,Polar.polar (B.base hf),
    Polar.polar (B.base hg)]
  unfold growth angular Polar.rate Polar.K Polar.H wedge
  ring

def Enters (f g : Coeff) (K : Set Plane) :=
  ∀ p ∈ rim K, 0 < wedge (vel g p) (vel f p)

def Exits (f g : Coeff) (K : Set Plane) :=
  ∀ p ∈ rim K, 0 < wedge (vel f p) (vel g p) ∨
    vel g p=0 ∧ ∃ d> (0:ℝ), vel f p=d • p

namespace Guard
variable (h : Guard g K) (hr : Rotor f) (hz : Trajectory f z)
include h hr hz

theorem cross_value (hw : 0 < (z t).2) (he : affine (z t) ∈ rim K)
    (hm : vel g (affine (z t)) ≠ 0) :
    ∃ v : ℝ → ℝ, ∃ r > (0:ℝ), v t=0 ∧ deriv v t =
      r*wedge (vel f (affine (z t))) (vel g (affine (z t))) ∧
      ∀ᶠ u in 𝓝 t, affine (z u) ∈ closure (inner K) → v u ≤ 0 := by
  obtain ⟨B,hB⟩ := h.patched hw he hm
  let u := B.u (affine (z t))
  let x := B.radius h u
  have hx : 0 < x := B.pos h u
  have ha : 0 < B.angular g x u := B.positive h.toRotor _ _ hB.2.2
  have hu : B.X (affine (z t))=x := (B.is_rim h hB.2.1).mp he
  have hh : affine (z t)=B.point u x := by rw [←hu];exact B.coords hB.2.1.ne'
  have hs : B.gap h z t=0 := sub_eq_zero.mpr hu
  let r := (z t).2*determinant B.N/(x*B.angular g x u)
  refine ⟨B.gap h z,r,div_pos (mul_pos hw B.posN) (mul_pos hx ha),hs,?_,?_⟩
  · have hd := (B.gap_rate h hr hz hB).deriv
    rw [hs,mul_zero,zero_add] at hd
    change deriv _ t=(z t).2*(x*B.growth f x u-(x*B.growth g x u/B.angular g x u)*B.angular f x u) at hd
    rw [hd,hh]
    unfold r
    rw [div_mul_eq_mul_div ((z t).2*determinant B.N),mul_assoc (z t).2,B.turn_identity h.toRotor hr]
    field_simp
  filter_upwards [B.patch_open h hz hB] with u hu hx
  rcases h.closure_cases hx with hh|hh
  · exact sub_nonpos.mpr ((B.inside h hu.2.1).mp hh).le
  exact sub_nonpos.mpr ((B.is_rim h hu.2.1).mp hh).le

theorem enter_past (hw : 0 < (z t).2) (he : affine (z t) ∈ rim K)
    (hs : Enters f g K) : ∀ᶠ u in 𝓝[<] t, affine (z u) ∉ closure (inner K) := by
  have hs := hs _ he
  have hm : vel g (affine (z t)) ≠ 0 := by intro e;simp [e,wedge] at hs
  obtain ⟨v,r,hr',hv,ht,hu⟩ := h.cross_value hr hz hw he hm
  rw [wedge_flip] at ht
  have ha := eventually_nhdsWithin_sign_eq_of_deriv_neg
    (ht.trans_lt (mul_neg_of_pos_of_neg hr' (neg_neg_of_pos hs))) hv
  filter_upwards [ha.filter_mono nhdsWithin_le_nhds,hu.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u ha hu hh hx
  rw [sign_pos (sub_pos.mpr (show u<t from hh))] at ha
  exact (sign_eq_one_iff.mp ha).not_ge (hu hx)

theorem exit_future (hw : 0 < (z t).2) (he : affine (z t) ∈ rim K)
    (hs : Exits f g K) : ∀ᶠ u in 𝓝[>] t, affine (z u) ∉ closure (inner K) := by
  rcases hs _ he with hs|⟨hm,d,hd,hv⟩
  · have hm : vel g (affine (z t)) ≠ 0 := by intro e;simp [e,wedge] at hs
    obtain ⟨v,r,hr',hv,ht,hu⟩ := h.cross_value hr hz hw he hm
    have ha := Ridge.rising hv (ht.symm ▸ mul_pos hr' hs)
    filter_upwards [ha,hu.filter_mono nhdsWithin_le_nhds] with u ha hu hx
    exact ha.not_ge (hu hx)
  have hs : spin g (affine (z t))=0 := by simp [spin,hm,wedge]
  have hc : Differentiable ℝ (spin g) := by unfold spin vel hom wedge;fun_prop
  have ht := (hc (affine (z t))).hasFDerivAt.comp_hasDerivAt t (hz.affine_rate hw.ne')
  rw [hv,smul_smul,h.toRotor.spin_turn _ _ hs] at ht
  have hneg : deriv (fun u => spin g (affine (z u))) t < 0 :=
    ht.deriv.trans_lt (neg_neg_of_pos (mul_pos (mul_pos hw hd) (h.rot _ (h.nonzero he.1))))
  filter_upwards [(eventually_nhdsWithin_sign_eq_of_deriv_neg hneg hs).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with u ha hh hx
  rw [sign_neg (sub_neg.mpr (show t<u from hh))] at ha
  exact (sign_eq_neg_one_iff.mp ha).not_ge (h.closed_spin hx)

theorem run_enter (hs : Enters f g K) (hw : 0 < (z a).2) (hp : affine (z a) ∈ inner K)
    (ht : a ≤ b) : affine (z b) ∈ inner K :=
  no_exit (x:=affine ∘ z) (inner_open h.finiteSize.isClosed) (affine_cont hz hw)
    (fun t hc hn => h.enter_past hr hz (hz.height_pos hw t) ((h.closure_cases hc).resolve_left hn) hs) hp ht

theorem run_exit (hs : Exits f g K) (hw : 0 < (z b).2) (hp : affine (z b) ∈ inner K)
    (ht : a ≤ b) : affine (z a) ∈ inner K :=
  no_entry (x:=affine ∘ z) (inner_open h.finiteSize.isClosed) (affine_cont hz hw)
    (fun t hc hn => h.exit_future hr hz (hz.height_pos hw t) ((h.closure_cases hc).resolve_left hn) hs) hp ht

end Guard
end Chambers.Wheel
