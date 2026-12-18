/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import FourCycles.PrimaryContinuation

/-! Strict ordering of contact signs in the band between two returns.
The compact continuation argument is adapted from FourCycles.PrimaryContinuation. -/
open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.DoubleParams
variable {p : DoubleParams} {a : Plane} {t x : ℝ}
private def signedGapE (p : DoubleParams) (a : Plane) (s t x : ℝ) := s*p.twistGap a (s*t,x)

variable {s : ℝ}

private theorem signed_derivsE (he : p.field.eval a = 0)
    (h : Confinement.HasRay (p.twist (s*t)).field a x) :
    let D := signedGapE p a s t
    let P := rayReturn (p.twist (s*t)).field a
    AnalyticAt ℝ D x ∧ deriv D x = s*(deriv P x-1) ∧ deriv (deriv D) x = s*iteratedDeriv 2 P x := by
  let P := rayReturn (p.twist (s*t)).field a
  let D := signedGapE p a s t
  have hp : AnalyticAt ℝ P x := (h.regular ((p.twist_stationary _ _).mpr he)).1
  have ha : AnalyticAt ℝ (P-id) x := hp.sub analyticAt_id
  have hd : deriv D =ᶠ[𝓝 x] fun y => s*deriv (P-id) y := by
    filter_upwards [ha.eventually_analyticAt] with y hy
    exact (hy.differentiableAt.hasDerivAt.const_mul s).deriv
  exact ⟨analyticAt_const.mul ha,hd.eq_of_nhds.trans (congrArg (s*·) (Moving.gap_derivs hp).1),
    hd.deriv_eq.trans ((ha.deriv.differentiableAt.hasDerivAt.const_mul s).deriv.trans
      (congrArg (s*·) (Moving.gap_derivs hp).2))⟩

namespace Band
variable (B : Band p a) {b : ℝ}

private def okE (s t x : ℝ) : Prop :=
  x ∈ Ioc B.l.r B.h.r ∧ (p.twist (s*t)).field.FirstHit (markRay a) (launch a x) (launch a x) ∧
    0 ≤ s*(deriv (rayReturn (p.twist (s*t)).field a) x-1)

private theorem ok_of_zeroE (hs : s ≠ 0) (hx : x ∈ Ioc B.l.r B.h.r)
    (h : Confinement.HasRay (p.twist (s*t)).field a x)
    (hf : signedGapE p a s t x = 0) (hd : 0 ≤ deriv (signedGapE p a s t) x) : B.okE s t x := by
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left hs)
  refine ⟨hx,?_,(signed_derivsE B.stationary h).2.1 ▸ hd⟩
  have hh := h.hit
  rwa [he] at hh

private theorem moves_leftE (hs : s ≠ 0) (hc : p.signedCriterion a s b)
    (ht : t ∈ Icc 0 b) (hk : B.okE s t x) :
    ∃ v ∈ Ioo t b, ∃ y < x, B.okE s v y := by
  obtain ⟨hx,hh,hd⟩ := hk
  let D := signedGapE p a s
  have hp := B.l.pos.trans hx.1
  have hzero : D t x = 0 := by simp [D,signedGapE,twistGap,rayReturn_eq hp hh]
  have h := twist_ray_of_hit B.stationary B.positive hp hh
  obtain ⟨hb,h₂⟩ := hc t ht x hp hh hd
  obtain ⟨ha,h₁,hdd⟩ := signed_derivsE B.stationary h
  have hneg : ∀ᶠ y in 𝓝[<] x, D t y < 0 := by
    apply Moving.left_negative ha hzero (h₁.symm ▸ hd)
    rw [h₁,hdd]
    exact fun h' => h₂ (sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hs))
  have hmul : HasDerivAt (fun v => s*v) s t := by simpa using (hasDerivAt_id t).const_mul s
  have hpair : ContinuousAt (fun w : Plane => (s*w.1,w.2)) (t,x) := by fun_prop
  have hw := hpair.eventually (twist_regular_ray B.stationary h).2
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hw
  obtain ⟨l,r,hxr,hr⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  have hi : ∀ᶠ y in 𝓝[<] x, y ∈ Ioo (max B.l.r l) x := Ioo_mem_nhdsLT (max_lt hx.1 hxr.1)
  obtain ⟨q,hq,hqx⟩ := (hi.and hneg).exists
  have reg (v : ℝ) (hv : v ∈ U) (y : ℝ) (hy : y ∈ Icc q x) :
      Confinement.HasRay (p.twist (s*v)).field a y :=
    hUV (a := (v,y)) ⟨hv,hr ⟨((le_max_right _ _).trans_lt hq.1).trans_le hy.1,hy.2.trans_lt hxr.2⟩⟩
  have cq : ContinuousAt (fun v => D v q) t :=
    ((twist_regular_ray B.stationary (reg t (mem_of_mem_nhds hU) q ⟨le_rfl,hq.2.le⟩)).1.continuousAt.comp
      (f := fun v => (s*v,q)) (hmul.continuousAt.prodMk continuousAt_const)).const_mul s
  have hpar := twist_increases B.stationary B.positive hp hh
  have hpos : 0 < deriv (fun v => D v x) t := by
    have hv := (differentiableAt_of_deriv_ne_zero hpar.ne').hasDerivAt
    have hu := ((hv.comp t hmul).const_mul s).deriv
    refine lt_of_lt_of_eq ?_ hu.symm
    rw [mul_left_comm,←pow_two]
    exact mul_pos hpar (sq_pos_of_ne_zero hs)
  have pos := eventually_nhdsWithin_sign_eq_of_deriv_pos hpos hzero
  have ex : ∀ᶠ v in 𝓝[>] t, v ∈ Ioo t b ∧ v ∈ U ∧ D v q < 0 ∧ 0 < D v x := by
    filter_upwards [Ioo_mem_nhdsGT hb,nhdsWithin_le_nhds hU,
      (cq.eventually_mem (Iio_mem_nhds hqx)).filter_mono nhdsWithin_le_nhds,
      pos.filter_mono nhdsWithin_le_nhds] with v hv hu h₁ h₂
    rw [sign_pos (sub_pos.mpr hv.1),sign_eq_one_iff] at h₂
    exact ⟨hv,hu,h₁,h₂⟩
  obtain ⟨v,hv,hu,hl,hh⟩ := ex.exists
  obtain ⟨y,hy,heq,hder⟩ := Moving.find_upcross hq.2 (fun y hy => (signed_derivsE B.stationary (reg v hu y hy)).1)
    hl.le hh.le
  have hy' := hy.2.lt_of_ne (fun e => hh.ne' (e ▸ heq))
  exact ⟨v,hv,y,hy',B.ok_of_zeroE hs
    ⟨((le_max_left _ _).trans_lt hq.1).trans_le hy.1,hy.2.trans hx.2⟩ (reg v hu y hy) heq hder⟩


private theorem no_ok (hs : s ≠ 0) (hb : 0 ≤ b) (hc : p.signedCriterion a s b)
    (hok : B.okE s 0 x) : False := by
  have he := B.stationary
  obtain ⟨v,hv,r,_,hmem⟩ := B.moves_leftE hs hc ⟨le_rfl,hb⟩ hok
  let l := min (s*v) (s*b)
  let u := max (s*v) (s*b)
  have hspec (t : ℝ) : s*t ∈ Icc l u ↔ t ∈ Icc v b := by
    unfold l u
    rcases lt_or_gt_of_ne hs with hn | hp
    · have hl := mul_le_mul_of_nonpos_left hv.2.le hn.le
      rw [min_eq_right hl,max_eq_left hl]
      simp only [mem_Icc,mul_le_mul_left_of_neg hn,and_comm]
    have hl := mul_le_mul_of_nonneg_left hv.2.le hp.le
    rw [min_eq_left hl,max_eq_right hl]
    simp only [mem_Icc,mul_le_mul_iff_right₀ hp]
  have hn : 0 ∉ Icc l u := by
    intro h
    exact hv.1.not_ge ((hspec 0).mp (by rwa [mul_zero])).1
  have contain (t y : ℝ) (ht : t ∈ Icc v b) (hy : B.okE s t y) :
      (s*t,y) ∈ B.signedReturns s l u := by
    refine ⟨⟨(hspec _).mpr ht,Ioc_subset_Icc_self hy.1⟩,hy.2.1,?_⟩
    rw [twist_deriv he (twist_ray_of_hit he B.positive (B.l.pos.trans hy.1.1) hy.2.1)]
    exact hy.2.2
  obtain ⟨⟨q,z⟩,hgez,hmax⟩ := (B.compact_signed (s := s) hn).exists_isMaxOn
    ⟨(s*v,r),contain v r ⟨le_rfl,hv.2.le⟩ hmem⟩ (continuous_fst.div_const s).continuousOn
  let t := q/s
  have hst : s*t = q := mul_div_cancel₀ _ hs
  have ht : t ∈ Icc v b := (hspec _).mp (hst.symm ▸ hgez.1.1)
  have hp : 0 < t := hv.1.trans_le ht.1
  have hq : q ≠ 0 := hst ▸ mul_ne_zero hs hp.ne'
  have hz := B.l.pos.trans_le hgez.1.2.1
  have hgood : B.okE s t z := by
    unfold okE
    rw [hst]
    obtain ⟨⟨_,hz'⟩,hh,hd⟩ := hgez
    rw [twist_deriv he (twist_ray_of_hit he B.positive hz hh)] at hd
    obtain ⟨L,h₀,hm,_⟩ := Perko.Chart.hit_loop ((p.twist_stationary q a).mpr he) B.positive hz hh
    exact ⟨Ioo_subset_Ioc_self (B.trapped_of_ne hq hz' L hm h₀).1,hh,hd⟩
  obtain ⟨w,hw,y,_,hy⟩ := B.moves_leftE hs hc ⟨hp.le,ht.2⟩ hgood
  have hle : s*w/s ≤ t := hmax (contain w y ⟨ht.1.trans hw.1.le,hw.2.le⟩ hy)
  rw [mul_div_cancel_left₀ _ hs] at hle
  exact hw.1.not_ge hle


private theorem gap_positive (hs : s ≠ 0) (hb : 0 ≤ b) (hc : p.signedCriterion a s b)
    (hx : x ∈ Ioo B.l.r B.h.r)  : 0 < signedGapE p a s 0 x := by
  by_contra! hf
  let M := B.outer
  have hM : p.field.PeriodicOrbit (range M.z) := ⟨M.z,M.ode,M.moves,⟨M.T,M.pos,M.per⟩,rfl⟩
  have he := B.stationary
  have hr := Confinement.disk_return hM B.outside he p.chart.hor_T B.h.pos B.h.hit
  have hh := Confinement.periodic_fixed hM B.outside he p.chart.hor_T B.h.pos B.h.hit
  have hzer : (p.twist (s*0)).field = p.field := by rw [mul_zero,twist_zero]; rfl
  have reg (y : ℝ) (hy : y ∈ Icc x B.h.r) : Confinement.HasRay (p.twist (s*0)).field a y := by
    rw [hzer]; exact hr y ⟨(B.l.pos.trans hx.1).trans_le hy.1,hy.2⟩
  have hval (y : ℝ) (h : rayReturn p.field a y = y) : signedGapE p a s 0 y = 0 := by
    unfold signedGapE twistGap
    rw [hzer,h,sub_self,mul_zero]
  obtain ⟨y,hy,hf,hd⟩ := Moving.find_upcross hx.2 (fun u hu => (signed_derivsE he (reg u hu)).1)
    hf (hval _ hh).ge
  have hok := B.ok_of_zeroE hs ⟨hx.1.trans_le hy.1,hy.2⟩ (reg y hy) hf hd

  exact B.no_ok hs hb hc hok

theorem outer_contracts (hs : s ≠ 0) (hb : 0 ≤ b) (hc : p.signedCriterion a s b) :
    s*(deriv (rayReturn p.field a) B.h.r - 1) < 0 := by
  by_contra! hd
  apply B.no_ok hs hb hc (x:=B.h.r)
  unfold okE
  rw [mul_zero,twist_zero]
  let M := B.outer
  have hM : p.field.PeriodicOrbit (range M.z) := ⟨M.z,M.ode,M.moves,⟨M.T,M.pos,M.per⟩,rfl⟩
  have he := B.stationary
  have hr := Confinement.disk_return hM B.outside he p.chart.hor_T B.h.pos B.h.hit
  have hh := Confinement.periodic_fixed hM B.outside he p.chart.hor_T B.h.pos B.h.hit
  have hx := (hr _ ⟨B.h.pos,le_rfl⟩).hit
  rw [hh] at hx
  exact ⟨⟨B.lt,le_rfl⟩,hx,hd⟩

private theorem right_negative {f : ℝ → ℝ} (hf : AnalyticAt ℝ f x) (hz : f x = 0)
    (hd : deriv f x ≤ 0) (hdd : deriv f x = 0 → deriv (deriv f) x < 0) :
    ∀ᶠ y in 𝓝[>] x, f y < 0 := by
  have h : ∀ᶠ y in 𝓝 x, x < y → deriv f y < 0 := by
    rcases hd.eq_or_lt with hn | hn
    · filter_upwards [eventually_nhdsWithin_sign_eq_of_deriv_neg (hdd hn) hn]
        with y hy hxy
      exact sign_eq_neg_one_iff.mp (hy.trans (sign_neg (sub_neg.mpr hxy)))
    filter_upwards [hf.deriv.continuousAt.eventually_mem (Iio_mem_nhds hn)] with y hy _
    exact hy
  obtain ⟨l,r,hx,hr⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h.and hf.eventually_analyticAt)
  filter_upwards [Ioo_mem_nhdsGT hx.2] with y hy
  have sub : Icc x y ⊆ Ioo l r := fun _ hz => ⟨hx.1.trans_le hz.1,hz.2.trans_lt hy.2⟩
  have anti : StrictAntiOn f (Icc x y) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun z hz => (hr (sub hz)).2.continuousAt.continuousWithinAt)
    rw [interior_Icc]
    exact fun z hz => (hr (sub (Ioo_subset_Icc_self hz))).1 hz.1
  exact (anti (left_mem_Icc.mpr hy.1.le) (right_mem_Icc.mpr hy.1.le) hy.1).trans_eq hz

theorem inner_expands (hs : s ≠ 0) (hb : 0 ≤ b) (hc : p.signedCriterion a s b) :
    0 < s*(deriv (rayReturn p.field a) B.l.r - 1) := by
  by_contra! hd
  let M := B.inner
  have hM : p.field.PeriodicOrbit (range M.z) := ⟨M.z,M.ode,M.moves,⟨M.T,M.pos,M.per⟩,rfl⟩
  have he := B.stationary
  have hr := Confinement.disk_return hM B.inside he p.chart.hor_T B.l.pos B.l.hit
  have hh := Confinement.periodic_fixed hM B.inside he p.chart.hor_T B.l.pos B.l.hit
  have hzer : (p.twist (s*0)).field = p.field := by rw [mul_zero,twist_zero]; rfl
  have h : Confinement.HasRay (p.twist (s*0)).field a B.l.r := by rw [hzer]; exact hr _ ⟨B.l.pos,le_rfl⟩
  have hx := h.hit
  have hfixed : rayReturn (p.twist (s*0)).field a B.l.r = B.l.r := by rw [hzer,hh]
  rw [hfixed] at hx
  have hd' : s*(deriv (rayReturn (p.twist (s*0)).field a) B.l.r-1) ≤ 0 := by rwa [hzer]
  obtain ⟨ha,h₁,hdd⟩ := signed_derivsE he h
  have hzero : signedGapE p a s 0 B.l.r = 0 := by unfold signedGapE twistGap; rw [hfixed,sub_self,mul_zero]
  have hn : ∀ᶠ y in 𝓝[>] B.l.r, signedGapE p a s 0 y < 0 := by
    apply right_negative ha hzero (h₁.symm ▸ hd')
    rw [h₁,hdd]
    intro h'
    exact (hc 0 ⟨le_rfl,hb⟩ _ B.l.pos hx h'.ge).2
      (sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hs))
  obtain ⟨y,hy,hny⟩ := ((show ∀ᶠ y in 𝓝[>] B.l.r, y ∈ Ioo B.l.r B.h.r from Ioo_mem_nhdsGT B.lt).and hn).exists
  exact (B.gap_positive hs hb hc hy).not_ge hny.le

end Band
end FourCycles.DoubleParams
