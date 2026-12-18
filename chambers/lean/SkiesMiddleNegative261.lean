import SkiesMiddleFlux261

/-! At least one secant test is negative at a central orbit. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Chart Wheel Trine
variable {w : Data} (h : w.Roots) {G : Set Plane} {x : Plane}
def dev (w : Data) (x : Plane) := 1-w.C*x.2
def Defect (w : Data) (x : Plane) (u : ℝ) := u≤0 ∧ (dev w x≠0 → u<0)

theorem decay {a u : ℝ} (ha : 0<a) (ht : u≤ -a*(dev w x)^2) : Defect w x u :=
  ⟨ht.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg _)),
    fun hh=>ht.trans_lt (mul_neg_of_neg_of_pos (neg_neg_of_pos ha) (sq_pos_of_ne_zero hh))⟩

include h
theorem one_off (hc : Binest.Circle w.f w.q G) : ∃x∈G,dev w x≠0 := by
  obtain ⟨x,hx,hh⟩ := Collar.meet hc.around (v:=(0,1)) (by simp)
  refine ⟨x,hx,fun he=>?_⟩
  have hp : x=w.q := by
    rw [w.zenith] at hh ⊢
    simp [wedge] at hh
    refine Prod.ext (by dsimp;linarith only [hh]) ((eq_div_iff h.hC.ne').mpr ?_)
    unfold dev at he;linarith only [he]
  exact hc.moving hx (hp.symm ▸ hc.zero)
theorem cone (r : Mast w) (hc : Binest.Circle w.f w.q G) (hx : x∈G) : r.Domain x :=
  ⟨h.middle_need hc hx,r.circle_sign h hc hx⟩
theorem total (hh : 0≤(lo w).δ) (hl : 0≤(hi w).δ) (hc : Binest.Circle w.f w.q G)
    (hx : x∈G) : Defect w x ((w.v+w.C)*(lo w).flux x+(w.A-w.C)*(hi w).flux x) := by
  obtain ⟨hy,_,_,hp⟩ := (lo w).terms h (cone h _ hc hx)
  have hq := ((hi w).terms h (cone h _ hc hx)).2.2.2
  have he : (w.v+w.C)*(lo w).grad x.2+(w.A-w.C)*(hi w).grad x.2=
      -(w.k*(w.A+w.v)/x.2)*(dev w x)^2 := by
    unfold Mast.grad lo hi dev;dsimp;field_simp;ring
  apply decay (div_pos (mul_pos h.posK (add_pos h.posA h.v)) hy)
  unfold Mast.flux;rw [←he]
  linarith only [mul_nonneg (mul_nonneg (add_pos h.v h.hC).le hh) hp,
    mul_nonneg (mul_nonneg (sub_pos.mpr (h.hB.trans h.hA)).le hl) hq]
theorem negative_test (hc : Binest.Circle w.f w.q G) : (lo w).δ<0 ∨ (hi w).δ<0 := by
  by_contra! hn
  obtain ⟨z,hz,_,⟨T,hT,ht⟩,rfl⟩ := hc.orbit
  let U := fun t=>(w.v+w.C)*(lo w).weight (z t)+(w.A-w.C)*(hi w).weight (z t)
  let V := fun t=>(w.v+w.C)*(lo w).flux (z t)+(w.A-w.C)*(hi w).flux (z t)
  have he (t : ℝ) : HasDerivAt U (V t) t := by
    have hu := hz t
    rw [field_eval] at hu
    have hd (r : Mast w) := r.dweight h hu (cone h r hc (mem_range_self t))
    exact ((hd _).const_mul _).add ((hd _).const_mul _)
  have hb (t : ℝ) : Defect w (z t) (V t) := total h hn.1 hn.2 hc (mem_range_self t)
  have hm : Antitone U := antitone_of_deriv_nonpos (fun t=>(he t).differentiableAt)
    (fun t=>by rw [(he t).deriv];exact (hb t).1)
  have hu (s t : ℝ) : U t≤U s := by
    obtain ⟨v,hv,he⟩ := ht.exists_mem_Ioc hT t s
    exact (show U t=U v by unfold U;rw [he]).trans_le (hm hv.1.le)
  obtain ⟨_,⟨t,rfl⟩,hh⟩ := one_off h hc
  have h₁ := (he t).deriv
  rw [show U=fun _=>U 0 from funext (fun t=>le_antisymm (hu 0 t) (hu t 0)),deriv_const] at h₁
  exact ((hb t).2 hh).ne h₁.symm

theorem upper_test (hc : Binest.Circle w.f w.q G) (ht : 0≤test w) : (hi w).δ<0 := by
  rcases negative_test h hc with he|he
  · linarith only [he,Mast.delta_diff w,mul_nonneg (add_pos h.posA h.v).le ht]
  exact he
theorem lower_test (hc : Binest.Circle w.f w.q G) (ht : test w≤0) : (lo w).δ<0 := by
  rcases negative_test h hc with he|he
  · exact he
  linarith only [he,Mast.delta_diff w,mul_nonpos_of_nonneg_of_nonpos (add_pos h.posA h.v).le ht]
end Chambers.Skies.Median