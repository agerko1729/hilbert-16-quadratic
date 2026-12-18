/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import FourCycles.BandDeformation
import FourCycles.BelowExpansion

/-! Return signs at both ends of a band under a terminal test.
    Adapted from the compact continuation in FourCycles.BandDeformation
    and the reduction in FourCycles.BelowExpansion. -/
open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.DoubleParams
variable {p : DoubleParams} {a : Plane} {t b s x : ℝ}
namespace Deformation
variable (w : Deformation p a) (B : Band p a)

private theorem no_start (hs : s ≠ 0) (hb : 0 ≤ b) (hc : w.terminalTest s b)
    (hok : w.surviving B s 0 x) : False := by
  have he := B.stationary
  obtain ⟨v,hv,r,hmem⟩ := w.next_terminal B hs hc ⟨le_rfl,hb⟩ hok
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
  have contain (t y : ℝ) (ht : t ∈ Icc v b) (hy : w.surviving B s t y) :
      (s*t,y) ∈ w.returns B s l u := by
    refine ⟨⟨(hspec _).mpr ht,Ioc_subset_Icc_self hy.1⟩,hy.2.1,?_,hy.2.2.2⟩
    have hp := B.l.pos.trans hy.1.1
    rw [w.partial_deriv he (w.disk he B.positive hp hy.2.1 y ⟨hp,le_rfl⟩)]
    exact hy.2.2.1
  obtain ⟨⟨q,z⟩,hh,hmax⟩ := (w.compact B (s := s) hn).exists_isMaxOn
    ⟨(s*v,r),contain v r ⟨le_rfl,hv.2.le⟩ hmem⟩ (continuous_fst.div_const s).continuousOn
  let t := q/s
  have hst : s*t = q := mul_div_cancel₀ _ hs
  have ht : t ∈ Icc v b := (hspec _).mp (hst.symm ▸ hh.1.1)
  have hp : 0 < t := hv.1.trans_le ht.1
  have hq : q ≠ 0 := hst ▸ mul_ne_zero hs hp.ne'
  have hz := B.l.pos.trans_le hh.1.2.1
  have hgood : w.surviving B s t z := by
    unfold surviving D
    rw [hst]
    obtain ⟨⟨_,hz'⟩,hh,hd,hgap⟩ := hh
    rw [w.partial_deriv he (w.disk he B.positive hz hh z ⟨hz,le_rfl⟩)] at hd
    exact ⟨Ioo_subset_Ioc_self (w.trapped B hq hz' hh),hh,hd,hgap⟩
  obtain ⟨d,hw,y,hy⟩ := w.next_terminal B hs hc ⟨hp.le,ht.2⟩ hgood
  have hle : s*d/s ≤ t := hmax (contain d y ⟨ht.1.trans hw.1.le,hw.2.le⟩ hy)
  rw [mul_div_cancel_left₀ _ hs] at hle
  exact hw.1.not_ge hle

theorem gap_gt (hs : s ≠ 0) (hb : 0 ≤ b) (hc : w.terminalTest s b)
    (hx : x ∈ Ioo B.l.r B.h.r) : 0 < w.D s 0 x := by
  by_contra! hfix
  let M := B.outer
  let N := B.inner
  have hM : p.field.PeriodicOrbit (range M.z) := ⟨M.z,M.ode,M.moves,⟨M.T,M.pos,M.per⟩,rfl⟩
  have hN : p.field.PeriodicOrbit (range N.z) := ⟨N.z,N.ode,N.moves,⟨N.T,N.pos,N.per⟩,rfl⟩
  have he := B.stationary
  have hr := Confinement.disk_return hM B.outside he p.chart.hor_T B.h.pos B.h.hit
  have hh := Confinement.periodic_fixed hM B.outside he p.chart.hor_T B.h.pos B.h.hit
  have hl := Confinement.periodic_fixed hN B.inside he p.chart.hor_T B.l.pos B.l.hit
  have hzer : w.f (s*0) = p.field := by rw [mul_zero,w.zero]
  have reg (y : ℝ) (hy : y ∈ Icc x B.h.r) : Confinement.HasRay (w.f (s*0)) a y := by
    rw [hzer]; exact hr y ⟨(B.l.pos.trans hx.1).trans_le hy.1,hy.2⟩
  have hval (y : ℝ) (h : rayReturn p.field a y = y) : w.D s 0 y = 0 := by
    unfold D motionGap
    rw [hzer,h,sub_self,mul_zero]
  obtain ⟨y,hy,hf,hd⟩ := Moving.find_upcross hx.2 (fun u hu => (w.derivs he (reg u hu)).1)
    hfix (hval _ hh).ge
  have hok : w.surviving B s 0 y := ⟨⟨hx.1.trans_le hy.1,hy.2⟩,w.hit hs (reg y hy) hf,
    (w.derivs he (reg y hy)).2.1 ▸ hd,(hval _ hl).ge⟩
  exact w.no_start B hs hb hc hok

theorem outer_contracts (hs : s ≠ 0) (hb : 0 ≤ b) (hc : w.terminalTest s b) :
    s*(deriv (rayReturn p.field a) B.h.r - 1) < 0 := by
  by_contra! hd
  let M := B.outer
  let N := B.inner
  have hM : p.field.PeriodicOrbit (range M.z) := ⟨M.z,M.ode,M.moves,⟨M.T,M.pos,M.per⟩,rfl⟩
  have hN : p.field.PeriodicOrbit (range N.z) := ⟨N.z,N.ode,N.moves,⟨N.T,N.pos,N.per⟩,rfl⟩
  have he := B.stationary
  have hr := Confinement.disk_return hM B.outside he p.chart.hor_T B.h.pos B.h.hit
  have hh := Confinement.periodic_fixed hM B.outside he p.chart.hor_T B.h.pos B.h.hit
  have hl := Confinement.periodic_fixed hN B.inside he p.chart.hor_T B.l.pos B.l.hit
  have hzer : w.f (s*0) = p.field := by rw [mul_zero,w.zero]
  have hx := (hr _ ⟨B.h.pos,le_rfl⟩).hit
  rw [hh] at hx
  apply w.no_start B hs hb hc (x:=B.h.r)
  unfold surviving D motionGap
  rw [hzer,hl,sub_self,mul_zero]
  exact ⟨⟨B.lt,le_rfl⟩,hx,hd,le_rfl⟩

theorem right_negative {f : ℝ → ℝ} (hf : AnalyticAt ℝ f x) (hz : f x = 0)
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

theorem inner_expands (hs : s ≠ 0) (hb : 0 < b) (hc : w.terminalTest s b) :
    0 < s*(deriv (rayReturn p.field a) B.l.r - 1) := by
  by_contra! hd
  let M := B.inner
  have hM : p.field.PeriodicOrbit (range M.z) := ⟨M.z,M.ode,M.moves,⟨M.T,M.pos,M.per⟩,rfl⟩
  have he := B.stationary
  have hr := Confinement.disk_return hM B.inside he p.chart.hor_T B.l.pos B.l.hit
  have hh := Confinement.periodic_fixed hM B.inside he p.chart.hor_T B.l.pos B.l.hit
  have hzer : w.f (s*0) = p.field := by rw [mul_zero,w.zero]
  have h : Confinement.HasRay (w.f (s*0)) a B.l.r := by rw [hzer]; exact hr _ ⟨B.l.pos,le_rfl⟩
  have hx := h.hit
  have hfixed : rayReturn (w.f (s*0)) a B.l.r = B.l.r := by rw [hzer,hh]
  rw [hfixed] at hx
  have hd' : s*(deriv (rayReturn (w.f (s*0)) a) B.l.r-1) ≤ 0 := by rwa [hzer]
  obtain ⟨ha,h₁,hdd⟩ := w.derivs he h
  have hzero : w.D s 0 B.l.r = 0 := by unfold D motionGap; rw [hfixed,sub_self,mul_zero]
  have hn : ∀ᶠ y in 𝓝[>] B.l.r, w.D s 0 y < 0 := by
    apply right_negative ha hzero (h₁.symm ▸ hd')
    rw [h₁,hdd]
    intro h'
    exact hc.1 0 ⟨le_rfl,hb⟩ _ B.l.pos hx
      (sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hs))
  obtain ⟨y,hy,hny⟩ := ((show ∀ᶠ y in 𝓝[>] B.l.r, y ∈ Ioo B.l.r B.h.r from Ioo_mem_nhdsGT B.lt).and hn).exists
  exact (w.gap_gt B hs hb.le hc hy).not_ge hny.le

end Deformation

namespace Below
theorem Disk.criterion (D : Disk p a) {b : ℝ} (hb : b ∈ Icc 0 (p.weakTime a))
    (H : ∀ t ∈ Icc 0 b, ∀ w : (p.expanded a t).BothRoots, HitTest w.params)
    (Hend : b ≠ p.weakTime a → ∀ w : (p.expanded a b).BothRoots, ∀ {m : Plane},
      0 < m.2 → m.2 < 1 → Nonempty (Graph w.params m.2) → False) :
    p.expandCriterion a b := by
  intro t ht x hx hh hn
  obtain ⟨w⟩ := D.roots (ht.2.trans hb.2) hx hh
  obtain ⟨hl,heq⟩ := D.location w (ht.2.trans hb.2)
  let A := p.recenter a t
  let m := w.change.map (A.map a)
  have hya : (A.map a).2 = a.2 := add_zero _
  have hma : m.2 = a.2/w.r := by rw [w.ordinate,hya]
  have hy : 0 < m.2 := by rw [hma]; exact div_pos D.pos w.hr
  have hm : m.2 ≤ 1 := by rw [hma]; exact (div_le_one w.hr).mpr hl
  have he := (p.expand_stationary a t).mpr D.he
  have hmark := A.equilibrium he
  have hs : 0 < w.change.scale := inv_pos.mpr (mul_pos (neg_pos.mpr neg_one_lt_zero) w.hr)
  have hpos := mul_pos hs hx
  have hhit := recenter_hit hh
  obtain ⟨hd,hdd⟩ := recenter_deriv he D.pos hx hh
  obtain ⟨hd',hdd'⟩ := ray_derivs w hs hmark (hya.symm ▸ D.pos) hx hhit
  have hr := w.hit_map hs hhit
  have he' := w.change.equilibrium hmark
  rw [hd,hd'] at hn
  obtain ⟨h₁,h₂⟩ := H t ht w he' hy hm hpos hr hn
  constructor
  · apply ht.2.lt_of_ne
    intro e
    have hlt := (div_lt_one w.hr).mp (hma ▸ h₁)
    have hne := mt heq.mpr hlt.ne
    subst b
    obtain ⟨_,g,_⟩ := graph_of_hit (D.regular w) he' hy hpos hr
    exact Hend hne w hy h₁ ⟨g⟩
  rw [hd,hd',hdd,hdd']
  exact fun h => mul_neg_of_pos_of_neg hs (h₂ h)

end Below
end FourCycles.DoubleParams
