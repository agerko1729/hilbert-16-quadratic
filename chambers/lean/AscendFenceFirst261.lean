import AscendFencePress261
import AscendFenceStop261

/-! Weak marked maxima with compact roots must have
vanishing first focal quantity even at an opposite wall. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles One.Stable Motion
open Bautin (model)
variable {p : Params} {E : ℝ}

theorem rising_shear {D : Point → ℝ} {x : Point} (hA : 0<x.2.1)
    (hd : 0≤col D rad x) (he : col D rad x=0 → 0<col D shear x) :
    ∃ v : Point, v.2.1=0 ∧ 0<v.2.2.1 ∧ v.2.2.2<0 ∧ 0<col (margin p) v x ∧ 0<col D v x := by
  have hm : col (margin p) shear x=x.2.1 := by
    rw [←glide_D shear (margin_reg p).contDiffAt.analyticAt.differentiableAt]
    have hv : (fun t => margin p (glide shear (x,t)))=(fun t => margin p x+t*x.2.1) := by
      funext t
      simp [margin,height,ceiling,shear,glide]
      ring
    rw [hv]
    simp
  obtain ⟨c,hc⟩ : ∃ c : ℝ, 0<col D shear x+c*col D rad x := by
    rcases hd.eq_or_lt with h|h
    · exact ⟨0,by simpa using he h.symm⟩
    exact ⟨(1-col D shear x)/col D rad x, by rw [div_mul_cancel₀ _ h.ne'];linarith⟩
  let w (t : ℝ) := shear+c • rad-t • bias
  have ht : Continuous w := by unfold w;fun_prop
  have hcol (f : Point → ℝ) : Continuous (fun t => col f (w t) x) := (fderiv ℝ f x).continuous.comp ht
  have h₀ (f : Point → ℝ) : col f (w 0) x=col f shear x+c*col f rad x := by
    simp [w,col]
  have hp : 0<col (margin p) (w 0) x := by rw [h₀,hm,(margin_deriv p x).2,mul_zero,add_zero];exact hA
  have hD : 0<col D (w 0) x := by rwa [h₀]
  obtain ⟨t,ht,hv,hu⟩ := (eventually_mem_nhdsWithin.and
    ((((hcol _).continuousAt.eventually_mem (Ioi_mem_nhds hp)).and
    ((hcol _).continuousAt.eventually_mem (Ioi_mem_nhds hD))).filter_mono
    (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))).exists
  change 0<t at ht
  refine ⟨w t,?_,?_,?_,hv,hu⟩ <;> simp [w,shear,bias,rad,ht]

namespace WideLast
variable {h : WideLast p E}

theorem focused_of_trace (h : WideLast p E) (ht : h.chart.field.trace h.src=0) : Focused h.chart := by
  obtain ⟨ha,hn⟩ := wide_vertex h.range h.zero h.upper ht
  have hd := (h.box.cap_zero h.range h.left.soft h.zero h.above).2
  rw [ha] at hd
  exact ⟨⟨h.range.hp,h.range.left,sub_pos.mpr h.range.right,hn,h.range.theta,h.box.beta⟩,hd⟩

theorem negative_shift (hp : LargerSide p) (hD : h.Dual) (ht : h.chart.field.trace h.src=0)
    (s : h.Radii) (hc : Cross h.chart h.src s.c) (hn : Hopf.first (model h.chart) h.src<0) : False := by
  obtain ⟨a,ha,hs,ha',ha''⟩ := h.graph
  have hr : Cross h.chart h.src s.r := s.high.resolve_left (fun hv => (hc.ray.pos.trans_le s.cr).ne' hv.1)
  obtain ⟨L,hL,hl⟩ := negative_test h.origin_zero ((trace _ _).symm.trans ht) h.origin_det hn hc.ray.pos
  obtain ⟨R,hR,hv,hret⟩ := Last.right_window hr ⟨hL.1,hL.2.le.trans s.cr⟩ hl.ne
  have hleft : ∀ᶠ u in 𝓝 h.u, Confinement.delta (fit p u).field (a u) L<0 := by
    have hd : ContinuousAt (fun u => Confinement.delta (fit p u).field (a u) L) h.u :=
      (physical ha hs (hret L ⟨le_rfl,(hL.2.trans (s.cr.trans_lt hR)).le⟩)).1.continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)
    exact hd.eventually_mem (Iio_mem_nhds (by rw [ha];exact hl))
  have hright := s.exterior hp ha hs ha'' (hL.2.trans_le s.cr) hR hv hret
  have hy : 0<(a h.u).2 := by rw [ha];exact h.upper
  have hA : 0<h.u.1 := h.range.pos
  have hat : ∀ᶠ w in 𝓝 (s.c,h.u), 0<margin p w → 0<h.D a w →
      Nonempty (Stack (fit p w.2) (a w.2)) := by
    filter_upwards [continuousAt_snd.fst.eventually_mem (Ioi_mem_nhds hA),
      continuousAt_snd.eventually (hs.continuousAt.snd.eventually_mem (Ioi_mem_nhds hy)),
      continuousAt_fst.eventually_mem (Ioo_mem_nhds hL.2 (s.cr.trans_lt hR)),
      continuousAt_snd.eventually (returns ha hs hret),continuousAt_snd.eventually ha',
      continuousAt_snd.eventually hleft,continuousAt_snd.eventually hright] with w hA hy hr hv hz hl hh hm hd
    exact wide_pulse (larger_fit hp hA) hz hy hm hr hv hl hd hh
  have hd := (physical ha hs hc.ray).1
  have hslope : 0≤col (h.D a) rad (s.c,h.u) := by
    rw [←radial hd.differentiableAt,d_eq,ha]
    exact (s.mid_slopes hp ha hs ha'' hc).2
  obtain ⟨v,hv,he,hj,h₁,h₂⟩ := rising_shear (p:=p) hA hslope (pushE ha hs hc)
  let P := fun w : Point => 0≤margin p w ∧ h.D a w=0
  let u := fun z => (glide v z).2
  have h₀ (w : Point) : u (w,0)=w.2 := by simp [u]
  have hbase : P (s.c,h.u) := by
    refine ⟨?_,?_⟩
    · change 0≤height (fit p h.u) (base (fit p h.u))
      rw [←height_eq h.range.hp]
      exact h.box.weak
    change Confinement.delta h.chart.field (a h.u) s.c=0
    rw [ha]
    exact sub_eq_zero.mpr hc.fix
  have hinit : ∀ᶠ n in (tail:Filter ℕ), u (((h.nests n).c,h.v n),0)=h.v n ∧ P ((h.nests n).c,h.v n) := by
    filter_upwards [ha''] with n ha
    refine ⟨h₀ _,?_,?_⟩
    · have hh := h.mirror n hp
      exact ((wide_alpha hh).mp ((h.nests n).larger_source hh).2).le
    change Confinement.delta (fit p (h.v n)).field (a (h.v n)) _=0
    rw [ha]
    exact sub_eq_zero.mpr (h.nests n).mid.fix
  have hβ : ∀ᶠ w in 𝓝 (s.c,h.u), 0<(fit p w.2).β :=
    (continuousAt_snd (p:=(s.c,h.u))).eventually ((beta_cont p h.u hA).eventually_mem (Ioi_mem_nhds h.box.beta))
  have hG := (glide_reg v).continuous
  apply h.tilt_step hp hD (s.cc.prodMk_nhds h.near) (h₀ _) hinit hbase
  rw [←stationary v (s.c,h.u)] at hat hβ
  filter_upwards [go_up (margin_reg p).contDiffAt.analyticAt h₁,go_up hd h₂,
    hG.continuousAt.eventually hat,hG.continuousAt.eventually hβ] with z hm ht hg hb
  refine ⟨hG.continuousAt.snd,fun hP hpos => ⟨?_,hb.le,_,hg (hP.1.trans_lt (hm hpos)) (hP.2.ge.trans_lt (ht hpos))⟩⟩
  rw [h₀]
  exact ⟨by simp [u,glide,hv],lt_add_of_pos_right _ (mul_pos hpos he),
    add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hpos hj)⟩

theorem first_flat (s : h.Radii) (hp : LargerSide p) (hD : h.Dual) (ht : h.chart.field.trace h.src=0) :
    Hopf.first (model h.chart) h.src=0 := by
  by_contra hn
  have hc := s.survives' ((trace _ _).symm.trans ht) hn
  rcases lt_or_gt_of_ne hn with hf|hf
  · exact negative_shift hp hD ht s hc hf
  obtain ⟨a,ha,hs,_,he'⟩ := h.graph
  have hh := (s.mid_slopes hp ha hs he' hc).2
  rw [(wide_vertex h.range h.zero h.upper ht).1] at hf
  exact ((h.focused_of_trace ht).falls hf.le hc).not_ge hh

end WideLast
end Chambers.Ascend
