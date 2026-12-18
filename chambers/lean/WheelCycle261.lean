import WheelNext261

/-! A compact guard carries a periodic orbit or a circuit. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Lift Limit
variable {f : Coeff} {K : Set Plane} {p : Space} {z : ℝ → Space}

def EdgeMotion (f : Coeff) (K : Set Plane) (z : ℝ → Space) :=
  Trajectory f z ∧ 0 < (z 0).2 ∧ ∀ t, affine (z t) ∈ rim K

namespace Guard
variable (h : Guard f K) (hj : NoOrbit f)
include h

theorem has_motion : ∃ z, EdgeMotion f K z := by
  obtain ⟨v,hv,ha⟩ := has_root f
  obtain ⟨r,hr,hm⟩ := h.point hv
  have hd : 0 < spin f (r • v) := by
    rw [h.toRotor.scale,ha,mul_zero,add_zero]
    exact mul_pos (sq_pos_of_pos hr) (h.rot _ hv)
  obtain ⟨z,hz,hw,_,hk⟩ := h.rim_through hm (spin_move hd)
  exact ⟨z,hz,hw,hk⟩

include hj

theorem after (hs : (zeros f).Finite) (hz : EdgeMotion f K z)
    (hp : p ∈ fixed f) (ht : Tendsto z atTop (𝓝 p)) :
    ∃ y, EdgeMotion f K y ∧ Trajectory f y ∧ Tendsto y atBot (𝓝 p) := by
  obtain ⟨q,hq,rfl⟩ : p ∈ up '' rim K := (h.compact_rim.image continuous_up).isClosed.mem_of_tendsto ht
    (Eventually.of_forall fun t => ⟨_,hz.2.2 t,up_affine (hz.1.mem t) (hz.1.height_pos hz.2.1 t)⟩)
  let B : Face := ⟨q,h.nonzero hq.1⟩
  have he : B.boundary h 0 = q := B.mid_wall h hq
  have h₀ : vel f (B.boundary h 0) = 0 := by
    rw [he]; simpa using (finite_zero (up_pos q).ne' hp.2).2
  obtain ⟨a,b,hab,hb⟩ := mem_nhds_iff_exists_Ioo_subset.mp (B.sparse h hs)
  obtain ⟨k,hk,hk'⟩ := exists_between hab.2
  obtain ⟨x,hx,hw,hx₀,hk₀⟩ := h.rim_through (B.mem h k) (hb ⟨hab.1.trans hk,hk'⟩ hk.ne')
  have hprior := B.arc_before h hk h₀ hj hx hw hx₀ hk₀
  obtain ⟨r,hr,hr'⟩ := h.end_bot hx.solution (hx.height_pos hw) (hj.inj hx) hk₀
  let S := up '' (B.boundary h '' Icc 0 k)
  have hcl : IsClosed S := ((isCompact_Icc.image (B.continuous_boundary h)).image continuous_up).isClosed
  have hm : r ∈ S := by
    apply hcl.mem_of_tendsto hr'
    filter_upwards [eventually_lt_atBot 0] with t ht
    exact ⟨_,hprior t ht,up_affine (hx.mem t) (hx.height_pos hw t)⟩
  obtain ⟨_,⟨d,hd,rfl⟩,rfl⟩ := hm
  have h₁ : vel f (B.boundary h d) = 0 := by
    simpa using (finite_zero (up_pos _).ne' hr.2).2
  have hd' : d = 0 := by
    by_contra hn
    exact hb ⟨hab.1.trans_le hd.1,hd.2.trans_lt hk'⟩ hn h₁
  rw [hd',he] at hr'
  exact ⟨x,⟨hx,hw,hk₀⟩,hx,hr'⟩

theorem carries_circuit (h₁ : ¬badFinite f) (h₂ : ¬badInfinity f) : circuit f := by
  have hs : SimpleZeros f := fun p hp hd => h₁ ⟨p,hp,.inl hd⟩
  have hfin := Zeros.finite ((infinity_regular_iff f).mp h₂).1 hs
  exact cycle_of_limits h₁ h₂ (P:=EdgeMotion f K)
    (fun _ hx => h.end_top hx.1.solution (hx.1.height_pos hx.2.1) (hj.inj hx.1) hx.2.2)
    (fun _ hx _ hp ht => h.after hj hfin hx hp ht) h.has_motion

theorem impossible (hf : f ∈ U) : False :=
  no_event hf (.inr (.inr (.inr (h.carries_circuit hj
    (fun h => no_event hf (.inl h)) (fun h => no_event hf (.inr (.inl h)))))))

end Guard
end Chambers.Wheel
