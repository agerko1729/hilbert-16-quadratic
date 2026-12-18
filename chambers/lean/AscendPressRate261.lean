import AscendPullBound261

/-! Bound at a descending saddle graph, using the
necessary fall across every intermediate tangent. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Flight
open FourCycles (Params)
variable {p : Params} (u : Flight p) {a : ℝ}
theorem above_end (h : slope u.b≤u.firstValue) (ha : 0<a) : slope u.b≤u.tangent a := by
  by_contra! hn
  obtain ⟨m,hm,hA⟩ := exists_between hn
  obtain ⟨l,hl,hlo⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t∈Ioo 0 a from Ioo_mem_nhdsGT ha).and
    (u.tangent_low.eventually (lt_mem_nhds (hA.trans_le h)))).exists
  obtain ⟨r,hr,hhi⟩ := ((eventually_gt_atTop a).and (u.end_high.eventually (lt_mem_nhds hA))).exists
  obtain ⟨x,hx,h₁⟩ := u.fall_at hl.1 hl.2 hlo hm
  obtain ⟨y,hy,h₂⟩ := u.rise_at ha hr hm hhi
  have hz : 0≤res p m 0 := by
    rw [first_sign u]
    exact mul_nonneg (first_weight u).le (sub_nonneg.mpr (hA.le.trans h))
  exact (quadratic_middle (hl.1.trans hx.1) (hx.2.trans hy.1)
    (u.angle_left hA) hz h₂).not_ge h₁


theorem large_angle (h : slope u.b≤u.firstValue) :
    ∀ᶠ y in atTop, 0≤railA p (u.tangent y) := by
  have hm := (u.north.shape (sub_pos.mpr u.good.upper) u.good.endneg).2.2.1
  have he : Continuous (fun m => 1-p.k*(m+slope u.b)) := by fun_prop
  have hs : 0<1-p.k*(slope u.b+slope u.b) := by linarith only [hm]
  filter_upwards [eventually_gt_atTop (0:ℝ),
    u.end_high.eventually (he.continuousAt.eventually_mem (Ioi_mem_nhds hs))] with y hy he
  rw [u.rail_gap]
  exact mul_nonneg (sub_nonneg.mpr (u.above_end h hy)) he.le

theorem large_low (h : slope u.b≤u.firstValue) :
    ∃ D : ℝ, ∀ y, 0<y → -D≤railA p (u.tangent y)*y := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 (u.large_angle h)
  obtain ⟨B,_,hb⟩ := u.tangent_bound
  have hf : Continuous (fun w : Plane => railA p w.1*w.2) := by unfold railA;fun_prop
  obtain ⟨D,hD⟩ := (((show IsCompact (Icc (-B) B ×ˢ Icc 0 R) from
    isCompact_Icc.prod isCompact_Icc).image hf)).bddBelow
  refine ⟨|D|,fun y hy => ?_⟩
  rcases le_total R y with hr|hr
  · exact (neg_nonpos.mpr (abs_nonneg _)).trans (mul_nonneg (hR y hr) hy.le)
  exact (neg_abs_le _).trans (hD ⟨(u.tangent y,y),⟨abs_le.mp (hb _ hy),hy.le,hr⟩,rfl⟩)

theorem large_high (h : slope u.b≤u.firstValue) :
    ∃ D : ℝ, ∀ y, 0<y → railA p (u.tangent y)*y≤D := by
  obtain ⟨B,_,hb⟩ := u.tangent_bound
  let S := Icc (min (slope u.b) (-B)) B
  let G := fun m => |railA p m|+|railB p m|+|res p m 0|
  have hc : Continuous G := by unfold G railA railB res;fun_prop
  obtain ⟨D,hD⟩ := ((show IsCompact S from isCompact_Icc).image hc).bddAbove
  have ha {m} (hm : m∈S) : G m≤D := hD (mem_image_of_mem _ hm)
  refine ⟨D,fun y hy => ?_⟩
  let a := u.tangent y
  have hu := abs_le.mp (hb y hy)
  have hG := ha (m:=a) ⟨(min_le_right _ _).trans hu.1,hu.2⟩
  have hP : |railA p a|≤D := by unfold G at hG; linarith [abs_nonneg (railB p a),abs_nonneg (res p a 0)]
  have hD := (abs_nonneg _).trans hP
  rcases le_total y 1 with hr|hr
  · exact (mul_le_mul_of_nonneg_right (le_abs_self _) hy.le).trans
      ((mul_le_of_le_one_right (abs_nonneg _) hr).trans hP)
  by_contra! hn
  have hh : slope u.b<a := (u.above_end h hy).lt_of_ne (by
    intro he
    rw [u.rail_gap,←he,sub_self,zero_mul,zero_mul] at hn
    exact hn.not_ge hD)
  have hf : Continuous (fun m => railA p m*y) := by unfold railA;fun_prop
  obtain ⟨m,hm,hq⟩ := ((show ∀ᶠ m in 𝓝[<] a, m∈Ioo (slope u.b) a from Ioo_mem_nhdsLT hh).and
    ((hf.continuousAt.eventually_mem (Ioi_mem_nhds hn)).filter_mono nhdsWithin_le_nhds)).exists
  have hv := ha (m:=m) ⟨(min_le_left _ _).trans hm.1.le,hm.2.le.trans hu.2⟩
  have hp := pos_of_mul_pos_left (hD.trans_lt hq) hy.le
  obtain ⟨b,hb,hv'⟩ := ((eventually_gt_atTop y).and (u.end_high.eventually (gt_mem_nhds hm.1))).exists
  obtain ⟨x,hx,he⟩ := u.fall_at hy hb hm.2 hv'
  have hX : 1≤x := hr.trans hx.1.le
  have hq' := hq.trans (mul_lt_mul_of_pos_left hx.1 hp)
  have hv : |res p m 0|<railA p m*x+railB p m := by
    unfold G at hv
    linarith only [hv,hq',abs_nonneg (railA p m),neg_abs_le (railB p m)]
  rw [res_expand p m x] at he
  linarith only [he,neg_abs_le (res p m 0),mul_lt_mul_of_pos_right hv (hy.trans hx.1),
    mul_le_mul_of_nonneg_left hX (abs_nonneg (res p m 0))]

theorem res_growth : ∃ B, ∀ y, 0<y → |res p (u.tangent y) y/(1+y)|≤B := by
  rcases le_total u.firstValue (slope u.b) with h|h
  · obtain ⟨B,hB⟩ := u.res_bounded h
    exact ⟨B,fun y hy => by rw [abs_of_nonneg (hB y hy).1];exact (hB y hy).2⟩
  obtain ⟨L,hL⟩ := u.large_low h
  obtain ⟨R,hR⟩ := u.large_high h
  let G := fun z : Ascend.Base × ℝ =>
    |(z.2+railB p z.1.2.1)*z.1.1+res p z.1.2.1 0*(1-z.1.1)|
  have hc : Continuous G := by unfold G railB res;fun_prop
  obtain ⟨D,hD⟩ := ((u.swept_compact.prod (show IsCompact (Icc (-L) R) from isCompact_Icc)).image hc).bddAbove
  refine ⟨D,fun y hy => ?_⟩
  let z := (u.sheet y,railA p (u.tangent y)*y)
  have hz : z∈u.swept ×ˢ Icc (-L) R := ⟨u.sheet_mem hy,hL y hy,hR y hy⟩
  have he : G z=|res p (u.tangent y) y/(1+y)| := by
    rw [res_expand p _ y]
    unfold G z sheet wing
    apply congrArg abs
    field_simp;ring
  rw [←he]
  exact hD (mem_image_of_mem _ hz)

end Chambers.Bautin.Sky.Flight