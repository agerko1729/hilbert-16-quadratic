/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import FourCycles.Main
import FourCycles.SourceSink
import AscendDrive261
import FourCycles.SinkRegion
import FourCycles.SinkExclusion
import FourCycles.LowerExclusion
import FourCycles.SourceReturn
import FourCycles.SourceLarge
import FourCycles.SourceTest
import FourCycles.BelowReturn
import FourCycles.PrimaryVariation

/-!
Specializations of the comparison theorems of FourCycles for the
degree-zero leading pair. The oblique source reduction takes one
isolated periodic orbit, with no transformed-constant hypothesis.
-/

open Set Filter FourCycles
open scoped Topology
noncomputable section
namespace ChamberInputs

/-- One short matched pair suffices for uniqueness in the high index
range. The strict index bound and nonexceptional ratio here can both be
obtained by perturbation once two hyperbolic orbits persist. -/
theorem high_sink_unique {p : Params} (hp : p.indefinite) (hq : 1/3 < p.q)
    (hne : p.nonexceptional) (ha : 0 < p.α) (s : Saddle.Flights p)
    (hs : s.e.duration ≤ s.i.duration) {m : Plane}
    (hm : p.field.attractingFocus m) (hy : 0 < m.2) :
    (p.field.nest m).encard ≤ 1 := by
  have hb : p.θ < p.β := lt_of_not_ge fun h => hs.not_gt (s.duration_order hp ha h)
  have hk := Saddle.k_pos p hp
  have H : Saddle.SinkRange p := ⟨hp.1,hp.2.2.1,hk,ha,Saddle.theta_pos p hp,hb⟩
  obtain ⟨hq',hA⟩ := H.high hq hs
  have hc := Oblique.high_range hp hq.le hq' hA ha hb
  have hg := s.gap_of_short H.regular H.index hk ha hs
  rcases lt_or_gt_of_ne hne with hlo | hhi
  · obtain ⟨u,rfl,_⟩ := Oblique.high_lower_exists hp hc hlo
    exact u.unique_of_large (u.b_pos hg) (u.b_large hg hq.le).le hm hy
  obtain ⟨u,rfl,_,hw⟩ := Oblique.high_upper_exists hp hc hhi
  have hbig : u.P/5 < u.b := by
    have h₀ : 1/5 ≤ u.p.t*u.p.q := by
      linarith only [mul_le_mul_of_nonneg_left hq.le u.t_pos.le,u.p.t_mul u.q_den.ne']
    have hi := u.b_gt hw (u.y_lt hg)
    unfold Oblique.Upper.b₀ at hi
    linarith only [hi,mul_le_mul_of_nonneg_right h₀ u.P_pos.le]
  have hu := (div_pos u.P_pos (show (0:ℝ)<5 by norm_num)).trans hbig
  exact u.unique_of_large hu hbig.le hw hm.1 hy

/-- Neutral curvature on the true ray. The only omitted range is the
one that changes to an oblique chart with two positive damping roots. -/
theorem source_curvature {p : Params} (hp : p.indefinite) (ha : p.α < 0)
    (hreg : p.q < 1/3 ∨ p.k/(1+p.q) ≤ p.A ∨
      Oblique.c p (Oblique.plus p) ≤ 0 ∨ p.t ≤ p.A*Oblique.plus p)
    {m : Plane} {r : ℝ} (hm : p.field.eval m = 0) (hy : 0 < m.2) (hr : 0 < r)
    (hf : p.field.FirstHit (markRay m) (launch m r) (launch m r))
    (hn : deriv (rayReturn p.field m) r = 1) :
    0 < iteratedDeriv 2 (rayReturn p.field m) r := by
  rcases lt_or_ge p.q (1/3) with hq | hq
  · exact (Params.low_positive hp hq).neutral ha hm hy hr hf hn
  rcases hreg with h | h | h
  · exact (hq.not_gt h).elim
  · exact Saddle.source_nonpositive_return hp ha hq h hm hy hr hf hn
  have hw : Saddle.WaveTest p := by
    rcases le_or_gt (Oblique.c p (Oblique.plus p)) 0 with hc | hc
    · obtain ⟨hu,_,he⟩ := Oblique.plus_large hp
      unfold Oblique.c at hc
      have hneg := neg_of_mul_neg_left
        (show (2*p.q-1)*Oblique.plus p < 0 by linarith only [hc]) hu.le
      have hpos : 0 < 1-2*p.q := by linarith
      apply Saddle.large_source_test hp ha hq (by linarith)
      apply (div_le_iff₀ (sq_pos_of_pos hpos)).mpr
      have hv := mul_nonneg
        (show 0 ≤ (1-2*p.q)*Oblique.plus p-1 by linarith only [hc])
        (show 0 ≤ (1-2*p.q)*p.k*Oblique.plus p+p.q by
          have := Saddle.k_pos p hp
          positivity)
      unfold Params.k at hv he
      linarith only [hv,congrArg (fun z => (1-2*p.q)^2*z) he]
    obtain ⟨h₁,h₂⟩ := Oblique.critical_of_section hp hc (h.resolve_left hc.not_ge)
    exact Saddle.critical_test hp ha hq h₁ h₂
  have H := p.saddleRange_of_cases (.inl hp)
  have hi : p.q ≠ -1 := by linarith
  obtain ⟨d⟩ := Saddle.ray_data p H hm hy hr hf
  let a := d.waves hi hn
  obtain ⟨he,hg⟩ := hw.response (d.rows hm hy ha) (d.is_match hm hy) a
  apply d.curvature_pos hn
  let c := d.o.curve.take (d.duration hn).le
  rcases he with h | h
  · exact Response.Order.Varying.low.compare_from_below c d.i.curve h a.rpos hg
  obtain ⟨t,ht,ht'⟩ := exists_between a.rpos
  exact (c.first_variation d.i.curve h (right_mem_Ioc.mpr a.rpos)
    (fun t ht => (hg t ht).le)).2 ⟨t,⟨ht,ht'⟩,hg _ ⟨ht,ht'⟩⟩

/-- The smaller input is low. The other input need only switch once
relative to it, without any monotonicity requirement above threshold. -/
theorem single_switch_variation {t : ℝ} (L R : Response.Order.Varying t) (ht : 0 < t)
    (hl : L.low) (h : R.toCurve.Upward L.toCurve)
    (hne : ∃ s ∈ Ioo 0 t, R.input s ≠ L.input s) (hz : R.z t = L.z t) :
    L.T t < R.T t := by
  have ht' : t ∈ Ioc 0 t := right_mem_Ioc.mpr ht
  have hle := R.toCurve.before_switch L.toCurve h ht' hz.le
  have hb : R.Barrier := by
    intro b hb
    have hb' := Ioo_subset_Ioc_self hb
    have hv := R.above_star hb' (fun v hv =>
      (hle v ⟨hv.1,(hv.2.trans hb.2).le⟩).trans (hl.z_le L ⟨hv.1,(hv.2.trans hb.2).le⟩))
    exact (R.of_above_star hb' hv).mono fun y hy =>
      ⟨(R.zmem b hb').1.trans_le hy.1,hy.2⟩
  apply (hb.compare R L ht' (fun s hs => hle s (Ioo_subset_Ioc_self hs))).2
  by_contra! he
  have hi := DoubleParams.response_input_agree R.toCurve L.toCurve
    (fun s hs => le_antisymm (hle s (Ioo_subset_Ioc_self hs)) (he s hs))
  obtain ⟨s,hs,hne⟩ := hne
  exact hne (hi s hs)

open Perko.Chart in
/-- The Lyapunov energy cannot be monotone on the whole excursion.
In particular a double damping zero is impossible. -/
private theorem no_double_root {c : Perko.Chart} {a : Plane}
    (hm : a ∈ c.field.marks) (hy : 0 < a.2) (hb : 0 < c.B) (r : ℝ)
    (hpoly : ∀ y : ℝ, c.B*y^2+c.d*y-(1+2*c.q)*c.g = c.B*(y-r)^2) : False := by
  obtain ⟨Γ, ⟨⟨z, hz, hm, ⟨T, hT, hp⟩, rfl⟩, _⟩, _, hs⟩ := hm
  let L : Loop c.field := ⟨z,hz,hm,T,hT,hp⟩
  have hy' : ∀ t, 0 < y L t := by
    rcases half_plane L with h | h
    · exact h
    have he := frame.surrounds_level (L := L) hs
    simp only [height] at he
    obtain ⟨_,t,ht⟩ := he
    exact (hy.not_gt (ht.trans (h t))).elim
  have hdamp (t : ℝ) : c.damping (y L t) = c.B*(y L t-r)^2/(y L t) := by
    apply (eq_div_iff (hy' t).ne').mpr
    unfold damping
    rw [sub_mul,div_mul_cancel₀ _ (hy' t).ne']
    linarith only [hpoly (y L t)]
  have hzero (t : ℝ) (h : c.damping (y L t) = 0) : y L t = r := by
    rw [hdamp,div_eq_zero_iff] at h
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (h.resolve_right (hy' t).ne')).resolve_left hb.ne'))
  obtain ⟨E,hp,hd⟩ := periodic_energy L
  have hmon : Monotone E := by
    apply monotone_of_deriv_nonneg (fun s => (hd s).differentiableAt)
    intro t
    rw [(hd t).deriv,hdamp]
    exact mul_nonneg (div_nonneg (mul_nonneg hb.le (sq_nonneg _)) (hy' t).le) (sq_nonneg _)
  have he (s : ℝ) : deriv E s = 0 := by
    have hh (t : ℝ) : E t = E s := by
      obtain ⟨u,hu,he⟩ := hp.exists_mem_Ioc L.pos t s
      rw [he]
      exact le_antisymm ((hmon hu.2).trans_eq (hp s)) (hmon hu.1.le)
    exact (show IsLocalMin E s from Eventually.of_forall fun t => (hh t).ge).deriv_eq_zero
  let f := fun s => (y L s-r)^2
  have hf (s : ℝ) : HasDerivAt f 0 s := by
    have h := he s
    rw [(hd s).deriv,mul_eq_zero,sq_eq_zero_iff] at h
    refine (((y_velocity L s).sub_const r).pow 2).congr_deriv ?_
    rcases h with h | h
    · simp [hzero _ h]
    · have hv := (mul_eq_zero.mp h).resolve_left (Real.exp_ne_zero _)
      simp [hv]
  obtain ⟨u,hu⟩ := damping_zero L
  apply frame.nonconstant L r
  intro s
  rw [height]
  have hh := is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt)
    (fun t => (hf t).deriv) s u
  change (y L s-r)^2 = (y L u-r)^2 at hh
  rw [hzero u hu, sub_self,zero_pow (by norm_num : 2 ≠ 0)] at hh
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hh)

open Oblique in
private theorem one_section {p : Params} (d : Definite.Direction p)
    (hp : p.saddleRange) {m : Plane} (hm : 0 < m.2)
    {Γ : Orbit} (hΓ : Γ ∈ p.field.nest m) : 0 < d.Y p.A := by
  obtain ⟨z,hz,hmo,⟨T,ht,hp'⟩,rfl⟩ := hΓ.1.1
  let L : Loop p.field := ⟨z,hz,hmo,T,ht,hp'⟩
  obtain ⟨a⟩ := Saddle.nonempty_twoArcs_of_range hp.1 hp.2.2.2 L hm hΓ.2.2
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc a.ab.le L.continuous.snd.continuousOn
    ⟨a.straddle.1.le,a.straddle.2.le⟩
  change (L.z t).2 = p.A at he
  have ht' : t ∈ Ioo a.a a.b := ⟨ht.1.lt_of_ne (fun h => a.straddle.1.ne (h.symm ▸ he)),
    ht.2.lt_of_ne (fun h => a.straddle.2.ne' (h ▸ he))⟩
  have hv := a.rising t ht'
  rw [Params.field_eval] at hv
  have hu : -p.t < (L.z t).1 := by
    apply (mul_lt_mul_iff_left₀ hp.1).mp
    simp only [he,div_eq_mul_inv] at hv
    unfold Params.t
    linarith only [hv]
  have hy := ordinate_pos p d.r d.root d.det.ne' hΓ.1.1 (enclosed_good (L := L) hΓ.2.2 hΓ.2.1)
    hm hΓ.2.2 (z := L.z t) (.inl (mem_range_self _))
  simp only [chart,d.σ_eq,one_mul,he] at hy
  simp only [Definite.Direction.Y,ordinate,chart,d.σ_eq,zeroTraceLine,one_mul]
  linarith only [hy,hu]

private theorem two_oblique_roots {p : Params} (d : Definite.Direction p)
    (hp : p.saddleRange) {m : Plane} (hm : 0 < m.2)
    {Γ : Orbit} (hΓ : Γ ∈ p.field.nest m)
    (ha : p.α < 0) (hr : p.A*d.r < p.t) (hb : 0 < d.v.B) :
    Nonempty d.v.BothRoots := by
  have hmark : m ∈ p.field.marks := ⟨Γ,hΓ⟩
  have hnew : d.change.map m ∈ d.v.field.marks := ⟨_,d.change.nest hΓ⟩
  have hpos := d.upper ((disk_marks p.field).subset_good hmark) hm
  have hsect := one_section d hp hm hΓ
  obtain ⟨r,_,he⟩ := Perko.Chart.mark_root hnew
  let s := -d.v.d/d.v.B-r
  have hs : d.v.d = -d.v.B*(r+s) := by
    have hn := hb.ne'
    dsimp only [s]
    field_simp
    ring
  have hpr : d.P*d.v.g = -d.v.B*r*s := by
    change (1+2*d.v.q)*_ = _
    linear_combination r*hs - he
  have hne : r ≠ s := by
    intro hh
    apply no_double_root hnew hpos hb r
    intro y
    change d.poly y = _
    rw [d.damping_roots hs hpr,← hh]
    ring
  have go {x y : ℝ} (hxy : x < y) (h₁ : d.v.d = -d.v.B*(x+y))
      (h₂ : d.P*d.v.g = -d.v.B*x*y) : Nonempty d.v.BothRoots := by
    have h := d.high_roots hxy hb hsect h₁ h₂ ha hr
    have hd := d.Y_diff (d.X x) p.A
    rw [d.YX] at hd
    have hx : 0 < x := by linarith only [hd,hsect,mul_pos d.Hpos (sub_pos.mpr h)]
    exact ⟨⟨x,y,hx,hxy,hb.ne',h₁,h₂⟩⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact go h hs hpr
  exact go h (by linarith only [hs]) (by linarith only [hpr])

/-- The remaining oblique branch is a two-positive-root chart below its
lower root. This reduction uses one actual surrounding orbit only. The
time reversal is recorded explicitly in the final scale inequality. -/
theorem small_oblique {p : Params} (d : Definite.Direction p)
    (hp : p.saddleRange) {m : Plane} (hy : 0 < m.2)
    {Γ : Orbit} (hΓ : Γ ∈ p.field.nest m) (htr : 0 < p.field.trace m)
    (ha : p.α < 0) (hr : p.A*d.r < p.t) (hq : 1 < d.v.q) (hb : 0 < d.v.B) :
    ∃ w : d.v.BothRoots, w.params.regular ∧ 1 < w.params.q ∧
      0 < w.params.L ∧ w.params.U < 0 ∧ 0 < w.params.V ∧
      (w.change.map (d.change.map m)).2 ∈ Ioo 0 1 ∧ w.change.scale < 0 := by
  obtain ⟨w⟩ := two_oblique_roots d hp hy hΓ ha hr hb
  have hlow := d.high_roots w.hrs hb (one_section d hp hy hΓ) w.sum w.prod ha hr
  have hhigh := hlow.trans (d.X_mono w.hrs)
  let v := w.params
  have hv := d.double_reg w hq.ne'
  have hqt := (sub_pos.mp d.k).trans hq
  have hL : 0 < v.L := by
    rw [d.double_L w]
    exact div_pos (mul_pos (sub_pos.mpr hqt) d.wpos)
      (mul_pos (sq_pos_of_pos d.Ppos) (sq_pos_of_pos hb))
  obtain ⟨k,hk,hi,ho⟩ := d.double_values w
  obtain ⟨hl,hh⟩ := d.double_zero w
  have hU : v.U < 0 := neg_of_mul_neg_right
    (hi.symm ▸ (d.negative hl w.hr.ne' (by linarith [d.A])).mpr hlow) hk.le
  have hV : 0 < v.V := pos_of_mul_pos_right
    (ho.symm ▸ neg_pos.mpr ((d.negative hh (w.hr.trans w.hrs).ne' (by linarith [d.A])).mpr hhigh)) hk.le
  let a := w.change.map (d.change.map m)
  have hmark : m ∈ p.field.marks := ⟨Γ,hΓ⟩
  have hm : 0 < a.2 := by
    rw [w.ordinate]
    exact div_pos (d.upper ((disk_marks p.field).subset_good hmark) hy) w.hr
  have hneg := mul_neg_of_neg_of_pos (neg_neg_of_pos hb) w.hr
  have htrace : v.field.trace a < 0 := by
    rw [w.trace,d.trace]
    exact div_neg_of_pos_of_neg htr hneg
  have hnew := w.change.nest (d.change.nest hΓ)
  have he := v.trace_at_zero hv a hnew.2.1
  unfold DoubleParams.A at he
  have hs : 0 < (a.2-1)*(a.2-v.K) := by linarith only [he,mul_neg_of_neg_of_pos htrace hm]
  rcases mul_pos_iff.mp hs with hh | hh
  · obtain ⟨g,_⟩ := v.graph_of_nest hv hm hnew
    have hK := sub_pos.mp hh.2
    obtain ⟨_,hw⟩ := g.high_active hv.1 hK
    exact (hV.not_gt (g.V_neg hv.1 (hw.bot.trans_lt hw.start).le hK)).elim
  exact ⟨w,hv,hq,hL,hU,hV,⟨hm,sub_neg.mp hh.1⟩,inv_lt_zero.mpr hneg⟩

open Oblique
theorem indefinite_count {p : Params} {m : Plane} (hp : p.indefinite)
    (hy : 0 < m.2) (hs : 0 < p.field.trace m) :
    (p.field.nest m).encard ≤ 2 := by
  by_cases hm : m ∈ p.field.marks
  swap
  · have he : p.field.nest m = ∅ := not_nonempty_iff_eq_empty.mp hm
    simp [he]
  have H := p.saddleRange_of_cases (.inl hp)
  have ha : p.α < 0 := by
    rcases Params.sign_of_upper_mark H hy hm with ⟨h,_⟩|⟨h,_⟩|⟨_,h⟩
    · exact (hs.not_gt h).elim
    · exact (hs.ne' h).elim
    exact h
  have he := ((disk_marks p.field).subset_good hm).1
  have hy' := Params.source_height H ha hy hm
  rcases lt_or_ge p.q (1/3) with hq | hq
  · rcases (Params.low_positive hp hq).sink_or_two he hy' with h | ⟨v,_,hv,_,z,hz,_,h₄⟩
    · exact h
    rw [←Params.hyperbolic_upper hv.reg hz] at h₄
    have h := (h₄.trans (v.field.hyperbolic_count z)).trans ((theorem_1_1 v.field).1 z)
    norm_num at h
  rcases le_or_gt (c p (plus p)) 0 with hc | hc
  · obtain ⟨h,_,hu⟩ := plus_large hp
    unfold c at hc
    have hn := neg_of_mul_neg_left (show (2*p.q-1)*plus p < 0 by linarith only [hc]) h.le
    have hv : 0 < 1-2*p.q := by linarith only [hn]
    apply Params.source_large_two hp hq (by linarith only [hn]) he hy'
    apply (div_le_iff₀ (sq_pos_of_pos hv)).mpr
    have hd := mul_nonneg (show 0 ≤ (1-2*p.q)*plus p-1 by linarith only [hc])
      (show 0 ≤ (1-2*p.q)*p.k*plus p+p.q by
        have := Saddle.k_pos p hp
        positivity)
    unfold Params.k at hd hu
    linarith only [hd,congrArg (fun z => (1-2*p.q)^2*z) hu]
  rcases le_or_gt p.t (p.A*plus p) with hr | hr
  · obtain ⟨hC,hp'⟩ := critical_of_section hp hc hr
    exact Params.source_critical_two hp hq he hy' hC hp'
  obtain ⟨h₁,h₂⟩ := plus_high hp hc
  let d : Definite.Direction p := ⟨plus p,hp.1,hp.2.2.1,Saddle.k_pos p hp,(plus_large hp).2.2,
    hc,zero_lt_one.trans h₁,h₂.ne'⟩
  obtain ⟨Γ,hΓ⟩ := hm
  obtain ⟨w,hv,hQ,hL,_,hV,⟨hy,hK⟩,_⟩ := small_oblique d H hy hΓ hs ha hr h₁ h₂
  rw [d.change.nest_count m, w.change.nest_count (d.change.map m)]
  have ht := DoubleParams.Below.count hv hQ hL hV hy hK
  apply (ENat.lt_add_one_iff (by simp : (2:ℕ∞) ≠ ⊤)).mp
  simpa only [show (2:ℕ∞)+1=3 from rfl] using lt_of_not_ge ht

end ChamberInputs
