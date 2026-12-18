import AscendRoofTrace261

/-! Raising the constant term opens a regular weak
middle crossing into a saturated triple while moving
outward across any putative opposite wall. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles One.Stable Motion
open FourCycles.Variation (κ)
open Bautin (model)
open Bautin.Sky (Flight)
variable {p : Params} {E : ℝ}

theorem boost {D : Point → ℝ} {x : Point} (hp : LargerSide p)
    (hA : 0<p.direction.A) (hk : κ p≤0) (hq : 1/2≤p.q)
    (hd : 0≤col D rad x) (he : col D rad x=0 → 0<col D bias x) :
    ∃ v : Point, outward p v.2 ∧ 0<col (margin p) v x ∧ 0<col D v x := by
  let m := margin p
  let u := Joint.pivot p 0-(1:ℝ) • shear
  have hj := margin_deriv p x
  have h₁ : ∀ᶠ b in atTop, 0<col m u x+b := by
    filter_upwards [eventually_gt_atTop (-col m u x)] with b hb;linarith
  have h₂ : ∀ᶠ b in atTop, ∃ c : ℝ, 0<col D u x+c*col D rad x+b*col D bias x := by
    rcases hd.eq_or_lt with h|h
    · have hz := he h.symm
      filter_upwards [eventually_gt_atTop (-col D u x/col D bias x)] with b hb
      exact ⟨0,by linarith only [(div_lt_iff₀ hz).mp hb]⟩
    apply Eventually.of_forall
    intro b
    exact ⟨(1-col D u x-b*col D bias x)/col D rad x,by rw [div_mul_cancel₀ _ h.ne'];linarith⟩
  obtain ⟨b,hb,h₁,c,h₂⟩ := ((eventually_gt_atTop (0:ℝ)).and (h₁.and h₂)).exists
  let v := u+c • rad+b • bias
  have hy (D : Point → ℝ) : col D v x=col D u x+c*col D rad x+b*col D bias x := by simp [v,col]
  exact ⟨v,pivot_outward hp hA hk hq zero_lt_one hb,by rw [hy,hj.1,hj.2];simpa using h₁,by rwa [hy]⟩

namespace WideLast
variable {h : WideLast p E}
theorem negative_rise (hp : LargerSide p) (hD : h.Single) (hu : Flight h.chart.flipped) (hE : E<sunken p) (ht : h.chart.field.trace h.src=0)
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
  have hk : κ h.chart≤0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.box.weak) hA.le
  obtain ⟨v,hv,h₁,h₂⟩ := boost (p:=h.chart) h.range (Y_wide_first h.box) hk (h.wall_index hp ht hu)
    hslope (push ha hs hc)
  change 0<col (margin p) v (s.c,h.u) at h₁
  let P := fun w : Point => 0≤margin p w ∧ h.D a w=0
  let u := fun z => (glide v z).2
  have h₀ (w : Point) : u (w,0)=w.2 := by simp [u]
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
  have hE : ∀ᶠ w in 𝓝 (s.c,h.u), E<w.2.2.1 :=
    continuousAt_snd.snd.fst.eventually_mem (Ioi_mem_nhds (h.back_margin hp hu hE))
  have hC : ∀ᶠ w in 𝓝 (s.c,h.u), outward (fit p w.2) v.2 :=
    ((continuousAt_snd (p:=(s.c,h.u))).prodMk continuousAt_const).eventually (outward_near h.range hv)
  rw [←stationary v (s.c,h.u)] at hat hβ hE hC
  have hm : ∀ᶠ z in 𝓝 ((s.c,h.u),(0:ℝ)), E≤(u z).2.1 ∧ outward (fit p (u z)) v.2 ∧
      (P z.1 → 0<z.2 → Full p (u z)) := by
    filter_upwards [go_up (margin_reg p).contDiffAt.analyticAt h₁,go_up hd h₂,
      hG.continuousAt.eventually hat,hG.continuousAt.eventually hβ,
      hG.continuousAt.eventually hE,hG.continuousAt.eventually hC] with z hm ht hg hb he hC
    exact ⟨he.le,hC,fun hP hpos =>
      ⟨hb.le,_,hg (hP.1.trans_lt (hm hpos)) (hP.2.ge.trans_lt (ht hpos))⟩⟩
  obtain ⟨T,hT,hg⟩ := Motion.duration hm
  let w (n : ℕ) := ((h.nests n).c,h.v n)
  let f (n : ℕ) (t : ℝ) := u (w n,t)
  apply h.obstruction hp (u:=f) hT hv.2.1
  filter_upwards [(s.cc.prodMk_nhds h.near).eventually hg,hinit] with n hg hP
  have h₀ : f n 0=h.v n := hP.1
  have h₁ (t : ℝ) : (f n t).1=(h.v n).1+t*v.2.1 := rfl
  have h₂ (t : ℝ) (ht : t∈Icc 0 T) : Full p (f n t) := by
    rcases ht.1.eq_or_lt with he|he
    · rw [←he,h₀];exact (h.members n).2.2.2
    exact (hg t ht).2.2 hP.2 he
  have h₃ (t : ℝ) (ht : t∈Icc 0 T) : LargerSide (fit p (f n t)) := by
    apply larger_fit hp
    rw [h₁]
    exact add_pos_of_pos_of_nonneg (h.mirror n hp).pos (mul_nonneg ht.1 hv.2.1.le)
  have hr (t : ℝ) : HasDerivAt (f n) v.2 t := by
    change HasDerivAt (fun t => h.v n+t • v.2) v.2 t
    simpa using ((hasDerivAt_id' t).smul_const v.2).const_add (h.v n)
  have hu := outward_safe (p:=p) (f:=f n) (T:=T) (by rw [h₀];exact (h.members n).2.2.1.target_mem)
    (by rw [h₀];exact hD n) (fun t ht => ⟨h₃ t ht,h₂ t ht,_,hr t,(hg t ht).2.1⟩)
  refine ⟨h₀,fun t _ => (hr t).continuousAt.continuousWithinAt,fun t ht => ⟨h₁ t,(hg t ht).1,?_,h₂ t ht⟩⟩
  exact fun hn => ((regular_iff _).mp (hu t ht)) (.inr (.inr (.inr hn)))

theorem opposite_flat (s : h.Radii) (hp : LargerSide p) (hD : h.Single) (hu : Flight h.chart.flipped) (hE : E<sunken p) (ht : h.chart.field.trace h.src=0) :
    Hopf.first (model h.chart) h.src=0 := by
  by_contra hn
  have hc := s.survives' ((trace _ _).symm.trans ht) hn
  rcases lt_or_gt_of_ne hn with hf|hf
  · exact negative_rise hp hD hu hE ht s hc hf
  obtain ⟨a,ha,hs,_,he'⟩ := h.graph
  have hh := (s.mid_slopes hp ha hs he' hc).2
  rw [(wide_vertex h.range h.zero h.upper ht).1] at hf
  exact ((h.focused_of_trace ht).falls hf.le hc).not_ge hh

end WideLast
end Chambers.Ascend
