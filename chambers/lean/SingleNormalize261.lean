import SingleVacancy261

/-! Normalizing the single real direction. The discriminant
inequality makes the residual angular quadratic definite. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Single
open Chambers.Affine Chart Wheel
variable {f g : Coeff}

structure Regime (f : Coeff) : Prop where
  mem : f ∈ U
  vacant : NoOrbit f
  single : angularTag f = 1
  high : leadingTag f = 2
  noSink : (Zeros.sinks f).ncard = 0

namespace Regime
variable (h : Regime f)
include h

theorem finite (p : Plane) (hp : vel f p = 0) (hd : 0 < det f p) : 0 < tr f p := by
  rcases lt_or_gt_of_ne (trace_ne_zero h.mem p hp hd) with ht|ht
  · have he : (Zeros.sinks f).Finite :=
      (Zeros.finite (regular_of_mem h.mem) (simple_of_mem h.mem)).subset fun _ hp => hp.1
    have hh := (ncard_pos he).mpr ⟨p,hp,hd,ht⟩
    rw [h.noSink] at hh
    exact hh.false.elim
  exact ht

theorem joined (hj : JoinedIn U f g) : Regime g := by
  have he := mk_eq_of_joined hj.joined_subtype
  have ht := tags_eq he
  have hp := profile_eq he
  exact ⟨hj.target_mem,Duet.Hyper.vacancy hj h.vacant,ht.1.symm.trans h.single,
    ht.2.symm.trans h.high,(congrArg (fun r => r.2.2.2) hp).symm.trans h.noSink⟩

theorem classified : ∀ x y, (x ≠ 0 ∨ y ≠ 0) →
    0 < Binary.halfJac (f 3) (f 4) (f 5) (f 9) (f 10) (f 11) x y := Binary.definite_iff.mp h.high

theorem reduce : ∃ g, Regime g ∧ Rect g ∧ g 6 ≠ 0 := by
  obtain ⟨M,_,hn,hj⟩ := Affine.normalize h.mem
  let g := change M 0 f
  have hg : Regime g := h.joined hj
  have hz : g 9 = 0 := hn.1
  have hs : g 10 ≠ 0 := by
    intro he
    have hv := hg.classified 1 0 (.inl one_ne_zero)
    simp [Binary.halfJac,hz,he] at hv
  let v := process g
  have hv : Regime v := hg.joined (joined_change (shear_direct hs) _ hg.mem)
  have hr : Rect v := processed hs hz
  by_cases ha : v 6 = 0
  · have ht : Tendsto (Duet.Hyper.lift v) (𝓝[>] 0) (𝓝 v) := by
      have he := (Duet.Hyper.lift_cont v).tendsto (v 6)
      rw [Duet.Hyper.lift_id hr,ha] at he
      exact he.mono_left nhdsWithin_le_nhds
    obtain ⟨a,ha,hj⟩ := (eventually_mem_nhdsWithin.and (ht.eventually (Duet.Hyper.near_join hv.mem))).exists
    change 0 < a at ha
    exact ⟨_,hv.joined hj,by simp [Rect,Duet.Hyper.lift,rect],ha.ne'⟩
  exact ⟨v,hv,hr,ha⟩

theorem signs (hr : Rect f) :
    0 < f 3 ∧ f 3 < 1 ∧ f 5 < 0 ∧ ∀ v : Plane, 0 < v.2 → 0 < ang f v := by
  obtain ⟨_,_,h9,h10,h11⟩ := hr
  have hk : 0 < f 3 := by simpa [Binary.halfJac,h9,h10] using h.classified 1 0 (.inl one_ne_zero)
  have hc : f 5 < 0 := by simpa [Binary.halfJac,h10,h11] using h.classified 0 1 (.inr one_ne_zero)
  have hd : delta f < 0 := by
    rcases lt_or_gt_of_ne (delta_ne_zero h.mem) with ht|ht
    · exact ht
    have he : angularTag f = 3 := ite_eq_left ht
    rw [h.single] at he
    contradiction
  rw [horizontal_delta h9] at hd
  have hv : f 4^2+4*(1-f 3)*f 5 < 0 := by
    have hu := neg_of_mul_neg_right hd (sq_nonneg (kappa f))
    simpa [disc,kappa,beta,h10,h11] using hu
  have ht : f 3 < 1 := by
    by_contra! hu
    nlinarith only [hv,sq_nonneg (f 4),mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hu) hc.le]
  refine ⟨hk,ht,hc,?_⟩
  intro v hy
  rw [show ang f v = v.2*((1-f 3)*v.1^2 - f 4*v.1*v.2-f 5*v.2^2) by
    simp [ang,hom,h9,h10,h11]; ring]
  apply mul_pos hy
  apply pos_of_mul_pos_right _ (sub_nonneg.mpr ht.le)
  nlinarith only [sq_nonneg (2*(1-f 3)*v.1-f 4*v.2),mul_neg_of_neg_of_pos hv (sq_pos_of_pos hy)]

end Regime
end Chambers.Single