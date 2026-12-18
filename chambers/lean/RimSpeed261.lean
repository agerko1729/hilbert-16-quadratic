import RimSheet261

/-! Signs of the two normal velocities. Interior stalls of
a graph must be equilibria. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel.Face
open Chambers.Affine
variable {B : Face} {f : Coeff} {K : Set Plane} {p : Plane} {b t A w d e : ℝ} {h : Guard f K}

theorem Ridge.derivative (g : Ridge B h b) (ht : 0<e*(b-t)) : 0 ≤ e*deriv (B.radius h) t := by
  by_contra! hn
  have hf := differentiableAt_of_deriv_ne_zero (right_ne_zero_of_mul hn.ne)
  have hv := (hf.hasDerivAt.const_sub (B.radius h t)).const_mul e
  have hw := (rising_sign (hv.deriv.symm ▸ (show 0<e*(-deriv (B.radius h) t) by linarith)) (by simp)).1
  rcases mul_pos_iff.mp ht with ⟨he,ht⟩|⟨he,ht⟩
  · have hl := sub_pos.mp ht
    obtain ⟨r,hr,hv⟩ := ((show ∀ᶠ r in 𝓝[>] t, r ∈ Ioo t b from Ioo_mem_nhdsGT hl).and hw).exists
    exact (mul_neg_of_pos_of_neg he (sub_neg.mpr (g.asc hl.le hr.2.le hr.1))).not_ge hv.le
  have hl := sub_neg.mp ht
  obtain ⟨r,hv,hr⟩ := (hw.and self_mem_nhdsWithin).exists
  exact (mul_neg_of_neg_of_pos he (sub_pos.mpr (g.desc hl.le (hl.trans hr).le hr))).not_ge hv.le

theorem Ridge.apex (g : Ridge B h b) (v : B.Vertical f A w d) :
    B.X (vel f (B.boundary h b))=0 := by
  rw [v.normal h b,(v.elevation h).flat (show IsLocalMax _ _ from Eventually.of_forall g.peak).deriv_eq_zero,
    sub_self,mul_zero]

theorem Ridge.flow (g : Ridge B h b) (v : B.Vertical f A w d)
    (ht : 0<e*(b-t)) (hz : vel f (B.boundary h t)≠0) :
    0<e*B.X (vel f (B.boundary h t)) := by
  let R := B.radius h
  let M := fun t => e*(w-(A+d*R t)*t)
  have hf (r) (hr : 0<e*(b-r)) : 0≤M r := by
    by_contra! hn
    have hn' := right_ne_zero_of_mul hn.ne
    obtain ⟨k,hk,hd⟩ := (v.elevation h).rate r hn'
    have hh := g.derivative hr
    rw [hd.deriv,mul_left_comm] at hh
    exact (mul_neg_of_pos_of_neg hk hn).not_ge hh
  have hh : 0 < M t := by
    refine lt_of_le_of_ne (hf t ht) (fun he => ?_)
    obtain ⟨k,hk,hd⟩ := B.rim_rate h hz
    rw [v.normal h t,(mul_eq_zero.mp he.symm).resolve_left (left_ne_zero_of_mul ht.ne'),mul_zero,mul_zero] at hd
    have hm : IsLocalMin M t := by
      have hc : Continuous (fun r => e*(b-r)) := by fun_prop
      filter_upwards [hc.continuousAt.eventually_const_lt ht] with r hr
      exact he.symm.le.trans (hf _ hr)
    have hp := ((((hd.const_mul d).const_add A).fun_mul (hasDerivAt_id' t)).const_sub w).const_mul e
    have hp' : deriv M t = -e*(A+d*R t) := by
      have ha := hp.deriv
      simp only [mul_zero,zero_mul,zero_add,mul_one] at ha
      exact ha.trans (by ring)
    rw [hm.deriv_eq_zero] at hp'
    exact mul_ne_zero (neg_ne_zero.mpr (left_ne_zero_of_mul ht.ne')) ((v.elevation h).away t).ne' hp'.symm
  rw [v.normal h t,mul_left_comm]
  exact mul_pos (B.pos h t) hh

theorem to_boundary (h : Guard f K) (hm : p∈rim K) (hx : 0<B.X p) : B.boundary h (B.u p)=p := by
  rw [boundary,←(B.is_rim h hx).mp hm,←B.coords hx.ne']

theorem Ridge.normal (g : Ridge B h b) (v : B.Vertical f A w d) (he : e≠0)
    (hp : p ∈ B.part K b e) (ht : B.X p < B.radius h b) (hz : vel f p≠0) :
    0 < e*B.X (vel f p) := by
  rcases eq_or_lt_of_le hp.2.1 with hx|hx
  · have hh := seam h he hp hx.symm
    rw [v.rate,hx.symm]; linarith [mul_neg_of_pos_of_neg v.pos hh]
  have hh := part_u hp hx
  have hn : b≠B.u p := fun he => ht.ne (by rw [he,←(B.is_rim h hx).mp hp.1])
  rw [←to_boundary h hp.1 hx] at hz ⊢
  exact g.flow v (lt_of_le_of_ne hh (mul_ne_zero he (sub_ne_zero.mpr hn)).symm) hz

end Chambers.Wheel.Face
