import WheelPull261
import WheelCompareOn261
import AscendBasinGuard261

/-! Negative radial bias gives strict inward motion, including
at any knot shared by the two fields. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Affine Lift
variable {f g : Coeff} {K : Set Plane} {d : ℝ}

def Inlet (f g : Coeff) (K : Set Plane) :=
  ∀ p∈rim K,0<wedge (vel g p) (vel f p) ∨ vel g p=0 ∧ ∃ d< (0:ℝ),vel f p=d • p

structure Follows (f g : Coeff) (K : Set Plane) : Prop where
  aligned : ∀ p∈rim K,vel g p=0 → vel f p=0
  compares : Comparison f g K

theorem Follows.pulls (hc : Follows f g K) (h : Guard g K) (hd : d<0) :
    Inlet (bias f d) g K ∧ RadialPull (bias f d) K := by
  have hi (p : Plane) (hp : p∈closure (inner K)) (hr : 0<spin g p) :
      0<wedge (vel g p) (vel (bias f d) p) := by
    have he : wedge (vel g p) (vel (bias f d) p)=wedge (vel g p) (vel f p)-d*spin g p := by
      rw [bias_vel];unfold spin wedge;dsimp;ring
    rw [he]
    exact sub_pos.mpr ((mul_neg_of_neg_of_pos hd hr).trans_le (hc.compares _ hp))
  constructor
  · intro p hp
    rcases h.moving hp with hr|hr
    · exact .inl (hi p (Guard.rim_closure hp) hr)
    exact .inr ⟨hr,d,hd,by rw [bias_vel,hc.aligned p hp hr,zero_add]⟩
  intro p hp hn s hs
  by_cases hu : 0<spin g p
  · have hv := hi p hp hu
    rw [hs,wedge_scale₂,wedge_flip] at hv
    exact neg_of_mul_pos_left hv (neg_nonpos.mpr hu.le)
  have hr := (h.closure_cases hp).resolve_left (fun hi => hu (h.positive hi hn))
  have hz := hc.aligned _ hr ((h.moving hr).resolve_left hu)
  rw [bias_vel,hz,zero_add] at hs
  have hd' : d=s := smul_left_injective ℝ hn hs
  exact hd' ▸ hd

namespace Guard
variable {z : ℝ → Space} {t a b : ℝ}
variable (h : Guard g K) (hr : Rotor f) (hz : Trajectory f z)
include h hr hz
theorem inlet_past (hw : 0 < (z t).2) (he : affine (z t) ∈ rim K)
    (hs : Inlet f g K) : ∀ᶠ u in 𝓝[<] t, affine (z u) ∉ closure (inner K) := by
  rcases hs _ he with hs|⟨hm,d,hd,hv⟩
  · have hm : vel g (affine (z t)) ≠ 0 := by intro e;simp [e,wedge] at hs
    obtain ⟨v,r,hr',hv,ht,hu⟩ := h.cross_value hr hz hw he hm
    rw [wedge_flip] at ht
    have ha := eventually_nhdsWithin_sign_eq_of_deriv_neg
      (ht.trans_lt (mul_neg_of_pos_of_neg hr' (neg_neg_of_pos hs))) hv
    filter_upwards [ha.filter_mono nhdsWithin_le_nhds,hu.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u ha hu hh hx
    rw [sign_pos (sub_pos.mpr (show u<t from hh))] at ha
    exact (sign_eq_one_iff.mp ha).not_ge (hu hx)
  have hs : spin g (affine (z t))=0 := by simp [spin,hm,wedge]
  have hc : Differentiable ℝ (spin g) := by unfold spin vel hom wedge;fun_prop
  have ht := (hc (affine (z t))).hasFDerivAt.comp_hasDerivAt t (hz.affine_rate hw.ne')
  rw [hv,smul_smul,h.toRotor.spin_turn _ _ hs] at ht
  have hpos : 0<deriv (fun u => spin g (affine (z u))) t :=
    ht.deriv.trans_gt (neg_pos.mpr (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hw hd) (h.rot _ (h.nonzero he.1))))
  filter_upwards [(eventually_nhdsWithin_sign_eq_of_deriv_pos hpos hs).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with u ha hh hx
  rw [sign_neg (sub_neg.mpr (show u<t from hh))] at ha
  exact (sign_eq_neg_one_iff.mp ha).not_ge (h.closed_spin hx)

theorem inlet_run (hs : Inlet f g K) (hw : 0 < (z a).2) (hp : affine (z a) ∈ inner K)
    (ht : a ≤ b) : affine (z b) ∈ inner K :=
  no_exit (x:=affine ∘ z) (inner_open h.finiteSize.isClosed) (affine_cont hz hw)
    (fun t hc hn => h.inlet_past hr hz (hz.height_pos hw t) ((h.closure_cases hc).resolve_left hn) hs) hp ht

end Guard
end Chambers.Wheel