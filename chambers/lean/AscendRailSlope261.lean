import AscendRailBound261

/-! A horizontal comparison for the separatrix tangent.
Its derivative at a prescribed level has the sign of a
quadratic in the ordinate. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Flight
open FourCycles (Params)
variable {p : Params} (u : Flight p) {a b c m : ℝ}

theorem rise_at (ha : 0<a) (hb : a<b) (hl : u.tangent a<m) (hr : m<u.tangent b) :
    ∃ y∈Ioo a b, 0≤res p m y := by
  by_contra! hn
  have he : 0<m-u.tangent b := by
    apply FourCycles.Excursion.upcross (f:=fun t => m-u.tangent t) hb
      (fun t ht => ((u.tangent_rate (ha.trans_le ht.1)).const_sub m).differentiableAt)
    · intro t ht hz
      have he := (sub_eq_zero.mp hz).symm
      have h₁ : a<t := lt_of_le_of_ne ht.1 (fun e => hl.ne (e.symm ▸ he))
      have h₂ : t<b := lt_of_le_of_ne ht.2 (fun e => hr.ne' (e ▸ he))
      have ht := ha.trans h₁
      have hd := hn t ⟨h₁,h₂⟩
      rw [←he] at hd
      rw [((u.tangent_rate ht).const_sub m).deriv]
      exact neg_pos.mpr (div_neg_of_neg_of_pos (div_neg_of_neg_of_pos hd (u.run_pos ht)) ht)
    exact sub_nonneg.mpr hl.le
  exact hr.not_ge (sub_pos.mp he).le

theorem fall_at (ha : 0<a) (hb : a<b) (hl : m<u.tangent a) (hr : u.tangent b<m) :
    ∃ y∈Ioo a b, res p m y≤0 := by
  by_contra! hn
  have he : 0<u.tangent b-m := by
    apply FourCycles.Excursion.upcross (f:=fun t => u.tangent t-m) hb
      (fun t ht => ((u.tangent_rate (ha.trans_le ht.1)).sub_const m).differentiableAt)
    · intro t ht hz
      have he := sub_eq_zero.mp hz
      have h₁ : a<t := lt_of_le_of_ne ht.1 (fun e => hl.ne' (e.symm ▸ he))
      have h₂ : t<b := lt_of_le_of_ne ht.2 (fun e => hr.ne (e ▸ he))
      have ht := ha.trans h₁
      have hd := hn t ⟨h₁,h₂⟩
      rw [←he] at hd
      rw [((u.tangent_rate ht).sub_const m).deriv]
      exact div_pos (div_pos hd (u.run_pos ht)) ht
    exact sub_nonneg.mpr hl.le
  exact hr.not_ge (sub_pos.mp he).le

theorem quadratic_middle (h : a<b) (h' : b<c) (hh : railA p m<0)
    (hl : 0≤res p m a) (hr : 0≤res p m c) : 0<res p m b := by
  have hd : (c-a)*res p m b-(c-b)*res p m a-(b-a)*res p m c=
      -railA p m*(c-a)*(b-a)*(c-b) := by
    unfold res railA;ring
  have he := mul_pos (mul_pos (mul_pos (neg_pos.mpr hh) (sub_pos.mpr (h.trans h'))) (sub_pos.mpr h))
    (sub_pos.mpr h')
  have hn := mul_nonneg (sub_nonneg.mpr h'.le) hl
  have hr' := mul_nonneg (sub_nonneg.mpr h.le) hr
  apply pos_of_mul_pos_right _ (sub_nonneg.mpr (h.trans h').le)
  linarith only [hd,he,hn,hr']

theorem quadratic_right (ha : 0<a) (h : a<b) (hh : 0<railA p m)
    (hl : res p m 0≤0) (hr : 0≤res p m a) : 0<res p m b := by
  have hd : a*res p m b-b*res p m a=(b-a)*(a*b*railA p m-res p m 0) := by
    unfold railA res;ring
  have ht := mul_pos (mul_pos ha (ha.trans h)) hh
  have he := mul_pos (sub_pos.mpr h) (show 0<a*b*railA p m-res p m 0 by linarith only [ht,hl])
  exact pos_of_mul_pos_right (by linarith only [hd,he,mul_nonneg (ha.trans h).le hr]) ha.le

theorem rail_gap (m : ℝ) : railA p m=(m-slope u.b)*(1-p.k*(m+slope u.b)) := by
  have he := (u.north.shape (sub_pos.mpr u.good.upper) u.good.endneg).2.1
  unfold railA
  linarith only [he]

theorem angle_left (hm : m<slope u.b) : railA p m<0 := by
  have hk : 0<p.k := sub_pos.mpr u.good.upper
  have he := (u.north.shape hk u.good.endneg).2.2.1
  rw [u.rail_gap]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hm) (by
    linarith only [he,mul_lt_mul_of_pos_left hm hk])

theorem angle_right {x : ℝ} (hx : slope u.b<x) : ∃ m∈Ioo (slope u.b) x, 0<railA p m := by
  have he := (u.north.shape (sub_pos.mpr u.good.upper) u.good.endneg).2.2.1
  have hh : 0<1-p.k*(slope u.b+slope u.b) := by linarith only [he]
  have hc : Continuous (fun m => 1-p.k*(m+slope u.b)) := by fun_prop
  obtain ⟨m,hm,hp⟩ := ((show ∀ᶠ m in 𝓝[>] (slope u.b), m∈Ioo (slope u.b) x from Ioo_mem_nhdsGT hx).and
    ((hc.continuousAt.eventually_mem (Ioi_mem_nhds hh)).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨m,hm,(u.rail_gap m).symm ▸ mul_pos (sub_pos.mpr hm.1) hp⟩

end Chambers.Bautin.Sky.Flight
