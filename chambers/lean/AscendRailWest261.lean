import AscendRoofTriple261

/-! Tangent levels just above the northern saddle must
be crossed downwards if the initial slope is higher.
Their quadratic residual forces a strict linear sign. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Flight
open FourCycles (Params)
variable {p r : Params} (u : Flight p)

theorem same_slope (v : Flight r) (hq : p.q=r.q) (hc : p.C=r.C) :
    slope u.b=slope v.b := by
  rcases lt_trichotomy (slope u.b) (slope v.b) with h|h|h
  · have hv := v.angle_left h
    have hh := u.rail_gap (slope u.b)
    rw [sub_self,zero_mul] at hh
    simp only [railA,Params.k,hq,hc] at hh hv
    exact (hv.ne hh).elim
  · exact h
  have hv := u.angle_left h
  have hh := v.rail_gap (slope v.b)
  rw [sub_self,zero_mul] at hh
  simp only [railA,Params.k,hq,hc] at hh hv
  exact (hv.ne hh).elim

theorem west_sign (hh : slope u.b<u.firstValue) :
    0<res p (slope u.b) 0 ∧ railB p (slope u.b)<0 := by
  let a := slope u.b
  have hz : 0<res p a 0 := by rw [first_sign u];exact mul_pos (first_weight u) (sub_pos.mpr hh)
  refine ⟨hz,?_⟩
  by_contra! hn
  let B := 1-p.A+(2*p.q-1)*off p
  let Q := fun m => 4*res p m 0*(1-p.k*(m+a))-(m-a)*B^2
  have h₁ := (u.north.shape (sub_pos.mpr u.good.upper) u.good.endneg).2.2.1
  have hQ : 0<Q a := by
    simp only [Q,sub_self,zero_mul,sub_zero]
    exact mul_pos (mul_pos (by norm_num) hz) (by unfold a;linarith only [h₁])
  have hq : Continuous Q := by unfold Q res;fun_prop
  obtain ⟨m,hm,hq⟩ := ((show ∀ᶠ m in 𝓝[>] a,m∈Ioo a u.firstValue from Ioo_mem_nhdsGT hh).and
    ((hq.continuousAt.eventually_mem (Ioi_mem_nhds hQ)).filter_mono nhdsWithin_le_nhds)).exists
  have h₀ : 0<res p m 0 := by rw [first_sign u];exact mul_pos (first_weight u) (sub_pos.mpr hm.2)
  have hgt : 0<(m-a)*Q m := mul_pos (sub_pos.mpr hm.1) hq
  obtain ⟨l,hl,hu⟩ := ((eventually_mem_nhdsWithin (a:=0) (s:=Ioi (0:ℝ))).and
    (u.tangent_low.eventually (lt_mem_nhds hm.2))).exists
  obtain ⟨r,hr,hv⟩ := ((eventually_gt_atTop l).and (u.end_high.eventually (gt_mem_nhds hm.1))).exists
  obtain ⟨y,hy,he⟩ := u.fall_at hl hr hu hv
  have hy := (show 0<l from hl).trans hy.1
  have hd : 4*res p m 0*(res p m y-railB p a*y)=
      (2*res p m 0+(m-a)*B*y)^2+(m-a)*Q m*y^2 := by
    rw [res_expand p m y,u.rail_gap]
    unfold railB B Q a;ring
  have hv := add_pos_of_nonneg_of_pos (sq_nonneg (2*res p m 0+(m-a)*B*y)) (mul_pos hgt (sq_pos_of_pos hy))
  rw [←hd] at hv
  have hp := pos_of_mul_pos_right hv (mul_nonneg (by norm_num) h₀.le)
  exact (lt_of_le_of_lt (mul_nonneg hn hy.le) (sub_pos.mp hp)).not_ge he

theorem no_both (hh : slope u.b<u.firstValue) (hp : Ascend.LargerSide p) :
    ∀ᶠ v in 𝓝 (Ascend.base p), ¬Nonempty (Flight (Ascend.fit p v).flipped) := by
  obtain ⟨hi,hl⟩ := u.west_sign hh
  let a := slope u.b
  have hc : Continuous (fun v => res (Ascend.fit p v) a 0) := by
    simp only [res,dip,off,g,Ascend.fit,Params.k];fun_prop
  have hB : Continuous (fun v => railB (Ascend.fit p v) a) := by
    simp only [railB,off,Ascend.fit];fun_prop
  have h₁ : 0<res (Ascend.fit p (Ascend.base p)) a 0 := by simpa using hi
  have h₂ : railB (Ascend.fit p (Ascend.base p)) a<0 := by simpa using hl
  filter_upwards [hc.continuousAt.eventually_mem (Ioi_mem_nhds h₁),
    hB.continuousAt.eventually_mem (Iio_mem_nhds h₂),
    continuousAt_fst.eventually_mem (Ioi_mem_nhds hp.pos)] with v hv hB hA
  rintro ⟨w⟩
  have hp := Ascend.larger_fit hp hA
  have he : slope w.b=a := w.same_slope u rfl rfl
  have h₃ : 0<res (Ascend.fit p v).flipped (slope w.b) 0 := by
    rw [he,(dual_rail hp _).1];exact div_pos hv (sq_pos_of_pos hp.pos)
  rw [first_sign w] at h₃
  have h₄ := (w.west_sign (sub_pos.mp (pos_of_mul_pos_right h₃ (first_weight w).le))).2
  rw [he,(dual_rail hp _).2] at h₄
  exact h₄.not_ge (div_pos (neg_pos.mpr hB) hp.pos).le

end Chambers.Bautin.Sky.Flight