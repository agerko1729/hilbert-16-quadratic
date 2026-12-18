import AscendRailSlope261

/-! When its initial slope is at most its final slope,
the mixed-separatrix tangent is nondecreasing. A weak
mark in the dual range is then excluded by the exact
logarithmic cofactor at the mark. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Flight
open FourCycles (Params)
variable {p : Params} (u : Flight p) (h : u.firstValue≤slope u.b) {a b : ℝ}
include h

theorem tangent_under (ha : 0<a) : u.tangent a≤slope u.b := by
  by_contra! hn
  obtain ⟨m,hm,hA⟩ := u.angle_right hn
  obtain ⟨l,hl,hlo⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t∈Ioo 0 a from Ioo_mem_nhdsGT ha).and
    (u.tangent_low.eventually (gt_mem_nhds (h.trans_lt hm.1)))).exists
  obtain ⟨r,hr,hhi⟩ := ((eventually_gt_atTop a).and (u.end_high.eventually (gt_mem_nhds hm.1))).exists
  obtain ⟨x,hx,h₁⟩ := u.rise_at hl.1 hl.2 hlo hm.2
  obtain ⟨y,hy,h₂⟩ := u.fall_at ha hr hm.2 hhi
  have hz : res p m 0≤0 := by
    rw [first_sign u]
    exact mul_nonpos_of_nonneg_of_nonpos (first_weight u).le (sub_nonpos.mpr (h.trans hm.1.le))
  exact (quadratic_right (hl.1.trans hx.1) (hx.2.trans hy.1) hA hz h₁).not_ge h₂

theorem tangent_over (ha : 0<a) : u.firstValue≤u.tangent a := by
  by_contra! hn
  obtain ⟨m,hm,hA⟩ := exists_between hn
  obtain ⟨l,hl,hlo⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t∈Ioo 0 a from Ioo_mem_nhdsGT ha).and
    (u.tangent_low.eventually (lt_mem_nhds hA))).exists
  obtain ⟨r,hr,hhi⟩ := ((eventually_gt_atTop a).and (u.end_high.eventually (lt_mem_nhds (hA.trans_le h)))).exists
  obtain ⟨x,hx,h₁⟩ := u.fall_at hl.1 hl.2 hlo hm
  obtain ⟨y,hy,h₂⟩ := u.rise_at ha hr hm hhi
  have hz : 0≤res p m 0 := by
    rw [first_sign u]
    exact mul_nonneg (first_weight u).le (sub_nonneg.mpr hA.le)
  exact (quadratic_middle (hl.1.trans hx.1) (hx.2.trans hy.1)
    (u.angle_left (hA.trans_le h)) hz h₂).not_ge h₁

theorem tangent_mono (ha : 0<a) (hab : a<b) : u.tangent a≤u.tangent b := by
  by_contra! hn
  obtain ⟨m,hm,hA⟩ := exists_between hn
  have hb := ha.trans hab
  have h₀ := (u.tangent_over h hb).trans_lt hm
  have h₁ := hA.trans_le (u.tangent_under h ha)
  obtain ⟨l,hl,hlo⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t∈Ioo 0 a from Ioo_mem_nhdsGT ha).and
    (u.tangent_low.eventually (gt_mem_nhds h₀))).exists
  obtain ⟨r,hr,hhi⟩ := ((eventually_gt_atTop b).and (u.end_high.eventually (lt_mem_nhds h₁))).exists
  obtain ⟨x,hx,hx'⟩ := u.rise_at hl.1 hl.2 hlo hA
  obtain ⟨y,hy,hy'⟩ := u.fall_at ha hab hA hm
  obtain ⟨z,hz,hz'⟩ := u.rise_at hb hr hm hhi
  exact (quadratic_middle (hx.2.trans hy.1) (hy.2.trans hz.1) (u.angle_left h₁) hx' hz').not_ge hy'

theorem ratio_nonneg (ha : 0<a) : 0≤u.ratioTerm a := by
  by_contra! hn
  have hd : 0<deriv (fun t => u.tangent a-u.tangent t) a := by
    rw [((u.tangent_rate ha).const_sub _).deriv]
    exact neg_pos.mpr (div_neg_of_neg_of_pos hn ha)
  have hs := eventually_nhdsWithin_sign_eq_of_deriv_pos hd (sub_self _)
  obtain ⟨t,ht,hh⟩ := (eventually_mem_nhdsWithin.and
    (hs.filter_mono (show 𝓝[>] a≤𝓝 a from nhdsWithin_le_nhds))).exists
  exact (sub_pos.mp (sign_eq_one_iff.mp (hh.trans (sign_pos (sub_pos.mpr ht))))).not_ge (u.tangent_mono h ha ht)

theorem not_weak (hp : Ascend.LargerSide p) (h₁ : p.q*p.t/p.k<u.firstValue)
    (hz : p.field.eval (Ascend.vertex p)=0) : False := by
  let a := Ascend.vertex p
  have he : vel (model p) a=0 := (Ascend.evalu p _).symm.trans hz
  have hs : 0<u.span a := by
    rw [u.span_run,he,Prod.snd_zero,sub_zero]
    exact u.run_pos hp.pos
  have hv := u.cofactor a hp.pos
  rw [he] at hv
  simp only [Prod.snd_zero,Prod.fst_zero,mul_zero,sub_self] at hv
  have hc := (mul_eq_zero.mp hv.symm).resolve_right hs.ne'
  have hk : 0<p.k := sub_pos.mpr hp.right
  have ha := (div_lt_iff₀ hk).mp (h₁.trans_le (u.tangent_over h hp.pos))
  have hf : p.q*p.t - p.k*u.tangent p.A-u.ratioTerm p.A<0 := by
    linarith only [ha,u.ratio_nonneg h hp.pos]
  have hh : p.A*(p.q*p.t-p.k*u.tangent p.A-u.ratioTerm p.A)=0 := by
    dsimp only [a,Ascend.vertex,term] at hc
    rw [show off p=(p.A-1)*p.t from rfl] at hc
    linarith only [hc,Ascend.id_t hp.hp]
  exact (mul_neg_of_pos_of_neg hp.pos hf).ne hh

end Chambers.Bautin.Sky.Flight
