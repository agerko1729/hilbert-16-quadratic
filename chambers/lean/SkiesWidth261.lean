import SkiesBlock261

/-! Motion of the mixed eastern row to small positive
abscissae. The eastern trace is clamped to zero after
the strong branch reaches its wall. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Trine.Data
open Chambers.Affine Wheel Skies Chart
variable (w : Data)
def smallWidth (A B : ℝ) := min B ((A-B)^2/(100*A))
def widthMix := smallWidth w.A w.B
def Small := w.C<w.widthMix ∧ w.v<w.widthMix
theorem width_pos {A B : ℝ} (hb : 0<B) (ha : B<A) : 0<smallWidth A B :=
  lt_min hb (div_pos (sq_pos_of_pos (sub_pos.mpr ha)) (mul_pos (by norm_num) (hb.trans ha)))

namespace Roots
variable {w} (h : w.Roots) {t X : ℝ}
include h

theorem east_safe (he : w.Right) (hd : w.d≤0) (hb : ∀N : Network w.f, ¬N.Pivot w.p) :
    w.target∈TraceWall.locus (-1) 1 := by
  obtain ⟨hp,hr⟩ := h.right_needs he
  have hg := h.after_gate hp.le
  apply h.wall hg _ (by norm_num) one_ne_zero (by simpa using hd) (by simpa using hr)
  intro hc
  obtain ⟨N⟩ := network_of_circuit hc
  obtain ⟨x,hx⟩ := N.pivot_of_three h.chart.infty.1 h.regular_roots h.chart.infty.2
  rcases h.focus hg hx.zero hx.focus with rfl|rfl
  · exact hb _ hx
  exact h.no_mixed hx he

theorem ridge_zero (he : w.Right) : w.trackEast 0=w := by
  have ht := (h.right_needs he).2
  rw [w.Etrace,sub_nonneg] at ht
  simp [trackEast,grade,min_eq_left ht,ridge,(w.zero_span h.hB).1,(w.zero_span h.hB).2,
    further,lesser,amp,weave_id]

theorem track_wall (he : w.Right) (hn : ¬w.Left) (hw : w.f∈U) (hd : w.d<0)
    (ht : t∈Ico 0 (1/w.A)) : (w.trackEast t).target∈TraceWall.locus (-1) 1 := by
  rcases ht.1.eq_or_lt with h₀|h₀
  · rw [←h₀,h.ridge_zero he]
    obtain ⟨hp,hr⟩ := h.right_needs he
    exact h.wall (h.after_gate hp.le) (fun hc=>(regular_iff _).mp hw (.inr (.inr (.inr hc))))
      (by norm_num) one_ne_zero (by simpa using hd.le) (by simpa using hr)
  have hp : 0<w.excess := add_pos (h.right_needs he).1 (mul_pos h.posB h.hC)
  have hx := lt_min hp (h.grade_lim ht).1
  have hv : (w.trackEast t).Roots := h.ridge_good ht
  refine hv.east_safe (h.move_east ht he) (h.ridge_W_neg ht hx.le (min_le_left _ _) hd).le ?_
  exact fun N hN=>hn (h.ward_west ⟨h₀,ht.2⟩ (min_le_left _ _) hd hN)

theorem smooth_track (ht : 0≤t) : Smooth w.trackEast t := by
  have hn := (h.start_amp ht).ne'
  constructor <;> dsimp [trackEast,grade,ridge,weave,further,lesser,amp,upperRoot,lowerRoot,splitRoot,spanP,spanS]
    <;> fun_prop (disch := assumption)

theorem end_track : (w.trackEast (1/w.A)).C=0 ∧ (w.trackEast (1/w.A)).v=0 ∧
    0<(w.trackEast (1/w.A)).B ∧ (w.trackEast (1/w.A)).B<(w.trackEast (1/w.A)).A := by
  let t := 1/w.A
  have hz : 1-w.A*t=0 := by simp [t,h.posA.ne']
  have hu : w.spanP t=0 := by unfold spanP amp;rw [hz,mul_zero,mul_zero]
  have hp : 0<w.spanS t := by
    apply pos_of_mul_pos_left _ h.posA.le
    unfold spanS t;field_simp [h.posA.ne']
    linarith only [mul_pos h.posA (add_pos h.posB h.v),mul_pos h.hC (sub_pos.mpr h.hA)]
  have ha : w.splitRoot t=w.spanS t := by unfold splitRoot;rw [hu,mul_zero,sub_zero,Real.sqrt_sq hp.le]
  have he : w.spanS t<w.further t := by
    have ht := w.end_large t
    unfold splitPoly at ht
    rw [hu] at ht
    have hh := h.start_amp (one_div_pos.mpr h.posA).le
    have hj : 0<w.further t := mul_pos hh h.posA
    apply lt_of_mul_lt_mul_right _ hj.le
    linarith only [ht,mul_pos (mul_pos hh (sub_pos.mpr h.hA)) (sub_pos.mpr (h.hB.trans h.hA))]
  change w.lowerRoot t=0 ∧ w.lesser t=0 ∧ 0<w.upperRoot t ∧ w.upperRoot t<w.further t
  simpa [lowerRoot,upperRoot,lesser,hz,ha] using And.intro hp he

theorem reaches_small (he : w.Right) (hn : ¬w.Left) (hw : w.f∈U) (hd : w.d<0) :
    ∃ v : Data,v.Roots ∧ v.Small ∧ v.Right ∧ w.DualPath v := by
  let t := 1/w.A
  have ht : 0<t := one_div_pos.mpr h.posA
  let g := w.trackEast
  have hs : Smooth g t := h.smooth_track ht.le
  obtain ⟨hc,hv,hb,ha⟩ := h.end_track
  have hh : 0<(g t).widthMix := width_pos hb ha
  have hx : 100*(g t).A≠0 := (mul_pos (by norm_num) (hb.trans ha)).ne'
  have hf : ContinuousAt (fun u=>(g u).widthMix) t :=
    hs.B.min (((hs.A.sub hs.B).pow 2).div (continuousAt_const.mul hs.A) hx)
  have he' : ∀ᶠ u in 𝓝[<] t,0<u ∧ (g u).Small :=
    ((continuousAt_const.eventually_lt continuousAt_id ht).and
      ((hs.C.eventually_lt hf (hc.trans_lt hh)).and (hs.v.eventually_lt hf (hv.trans_lt hh)))).filter_mono nhdsWithin_le_nhds
  obtain ⟨u,⟨hu,h₁⟩,h₂⟩ := (he'.and eventually_mem_nhdsWithin).exists
  have hu' : u∈Ico 0 (1/w.A) := ⟨hu.le,h₂⟩
  refine ⟨g u,h.ridge_good hu',h₁,h.move_east hu' he,?_⟩
  have hj {v : ℝ} (hv : v∈Icc 0 u) : v∈Ico 0 (1/w.A) := ⟨hv.1,hv.2.trans_lt h₂⟩
  have hl := arc (g:=g) hu.le (fun _ hv=>h.smooth_track hv.1) (fun _ hv=>h.ridge_good (hj hv))
    (fun _ hv=>h.track_wall he hn hw hd (hj hv))
  rw [show g 0=w from h.ridge_zero he] at hl
  exact hl

end Roots
end Chambers.Trine.Data