import SctCutForm261

/-! A guard of a weak secant field reaches its largest
    radius on the positive horizontal ray. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Cut
open Chambers.Affine Wheel
variable {P : Base} {K : Set Plane} {p : Plane}

theorem radial_rate {x : ℝ → Plane} {t k : ℝ} (hd : HasDerivAt x (k • vel P.W (x t)) t) :
    HasDerivAt (Affine.sq ∘ x) (-2*k*(x t).2*SecWeak.D P.a P.b (-P.h) (x t)) t := by
  apply (Sense.rrule hd).congr_deriv
  simp [Collar.dot,vel,Base.W,hom,SecWeak.S,SecWeak.D];ring

theorem radius (hg : SecWeak.Gap P.a P.b (-P.h)) (h : Guard P.W K) (hp : p∈rim K) : Affine.sq p≤1 := by
  have hc : Continuous Affine.sq := by unfold Affine.sq;fun_prop
  obtain ⟨q,hq,hm⟩ := h.compact_rim.exists_isMaxOn ⟨p,hp⟩ hc.continuousOn
  apply (hm hp).trans
  have hn := h.nonzero hq.1
  rcases h.moving hq with hv|hv
  swap
  · rw [hg.solve hn hv];norm_num [Affine.sq]
  let B : Wheel.Face := ⟨q,hn⟩
  let z := B.boundary h
  have hstart : z 0 = q := B.boundary_start h hq
  have hl : IsLocalMax (Affine.sq ∘ z) 0 := Eventually.of_forall fun x=>by rw [comp_apply,comp_apply,hstart];exact hm (B.mem h x)
  obtain ⟨k,hk,hd⟩ := B.boundary_d h 0 (show 0<spin P.W (z 0) from hstart.symm ▸ hv)
  have he := hl.hasDerivAt_eq_zero (radial_rate hd)
  change -2*k*(z 0).2*SecWeak.D P.a P.b (-P.h) (z 0)=0 at he
  rw [hstart] at he
  have hy : q.2=0 := (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (hg.pos hn).ne')).resolve_left (by positivity)
  have hx : 0≤q.1 := by
    by_contra! hu
    have hneg (t : ℝ) (ht : 0<t) : (z t).2<0 := by
      have he : (z t).2=B.radius h t*(t*q.1) := by simp [z,Wheel.Face.boundary,Wheel.Face.point,Wheel.Face.dir,Wheel.Face.M,B,act,perp,hy,mul_comm]
      rw [he];exact mul_neg_of_pos_of_neg (B.pos h t) (mul_neg_of_pos_of_neg ht hu)
    have hw : StrictMonoOn (Affine.sq ∘ z) (Icc (0:ℝ) 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc ..) (hc.comp (B.continuous_boundary h)).continuousOn
      intro t ht
      rw [interior_Icc] at ht
      have hl := hneg t ht.1
      have hn:=h.nonzero (B.mem h t).1
      have hh : vel P.W (z t)≠0 := by
        intro hh
        have hc : z t=(1,0) := hg.solve hn hh
        rw [hc] at hl;exact lt_irrefl _ hl
      obtain ⟨u,hu,hd⟩:=B.boundary_d h t ((h.moving (B.mem h t)).resolve_right hh)
      rw [(radial_rate hd).deriv]
      exact mul_pos (mul_pos_of_neg_of_neg (by linarith only [hu]) hl) (hg.pos hn)
    have ht := hw (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
    rw [comp_apply,comp_apply,hstart] at ht
    exact ht.not_ge (hm (B.mem h 1))
  have hq : q.1<1 := by
    have he : spin P.W q=q.1^2*(1-q.1) := by simp [spin,wedge,Base.W,SecWeak.S,vel,hom,hy];ring
    exact sub_pos.mp (pos_of_mul_pos_right (he ▸ hv) (sq_nonneg _))
  unfold Affine.sq;rw [hy]
  nlinarith only [hx,hq]

theorem bounded (v : P.Loose) (h : Guard P.W K) (hp : p∈rim K) : ‖p‖≤1 := by
  have hs:=radius v.gap h hp
  unfold Affine.sq at hs
  change max |p.1| |p.2|≤1
  refine max_le (abs_le.mpr ⟨?_,?_⟩) (abs_le.mpr ⟨?_,?_⟩) <;>
    nlinarith only [hs,sq_nonneg p.1,sq_nonneg p.2]

end Chambers.Sct.Cut
