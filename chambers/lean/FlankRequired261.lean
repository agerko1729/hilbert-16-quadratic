import FlankIndex261
import FlankUnique261
open Set
noncomputable section
namespace Chambers.Tests
open Chambers.Affine
open Chambers.Offset (Raw)
variable {p : Raw} {m n : Plane}
theorem Strong.forces_roots (h : Strong p) (hb : p.B < 0) (he : vel p.make m=0)
    (hy : 0<m.2) (ht : tr p.make m≠0) (hw : ¬Narrow (field p.make) m) :
    Nonempty (chart p).BothRoots := by
  apply Classical.byContradiction
  intro hk
  apply hw
  by_cases hg : p.g=0
  · exact h.narrow_line hg he ht
  rcases lt_or_gt_of_ne (mul_ne_zero h.polar hg) with hn|hn
  · have hw : 0 < p.N := by unfold Raw.N; rw [mul_assoc]; exact mul_pos_of_neg_of_neg hb hn
    exact opposite_narrow hw h.q h.gap hy
  intro G hG₀ H hH₀
  have hG := hG₀.1.1
  have hs := hG₀.2.2
  rw [spec] at hG
  obtain ⟨z,hz,hz',⟨T,hT,hper⟩,e⟩ := hG
  let L : FourCycles.Loop (chart p).field := ⟨z,hz,hz',T,hT,hper⟩
  have hl : ∀ t, 0 < (L.z t).2 := by
    rcases FourCycles.Perko.Chart.half_plane L with hl|hl
    · exact hl
    obtain ⟨s,hs⟩ := (FourCycles.Perko.Chart.frame.surrounds_level
      (show FourCycles.Surrounds (range L.z) m from e.symm ▸ hs)).2
    simp only [FourCycles.Perko.Chart.height] at hs
    exact ((hl s).not_gt (hy.trans hs)).elim
  obtain ⟨w⟩ := FourCycles.Perko.Chart.positive_pair L hl hb hn
  exact (hk ⟨w⟩).elim

theorem Both.required (w : (chart p).BothRoots) (hb : p.B<0) (hq : p.q<0 ∨ 1<p.q) (he : p.q≠ -1)
    (ha : p.B^2+4*(1-p.q)*p.C < 0) (hm : vel p.make m=0) (hy : 0<m.2)
    (ht : tr p.make m≠0) (hf : (tr p.make m)^2<4*det p.make m)
    (hn : m≠n) (hz : vel p.make n=0) (hd' : 0<det p.make n)
    (h : ¬Narrow (field p.make) m) :
    p.q<0 ∧ n.2<0 ∧ tr p.make m<0 ∧ 0<tr p.make n ∧ w.s<m.2 ∧ 0<w.params.U := by
  have hd : 0<det p.make m := by linarith only [hf,sq_nonneg (tr p.make m)]
  have hp := Both.regular w hq he
  have hm' := hm
  rw [←field_eval,spec] at hm'
  have hγ : (chart p).field.trace m=tr p.make m := by rw [←spec,field_trace]
  have hr₀ : 0 < -(chart p).B*w.r := mul_pos (neg_pos.mpr hb) w.hr
  have ht' : w.params.field.trace (w.change.map m) ≠ 0 := by
    rw [w.trace,hγ];exact div_ne_zero ht hr₀.ne'
  have hy' : 0<(w.change.map m).2 := by rw [w.ordinate];exact div_pos hy w.hr
  have hn' : ¬(w.params.field.nest (w.change.map m)).Subsingleton := by
    intro h'
    apply h
    rw [spec]
    exact Narrow.pull w.change h'
  have hr := (ChamberInputs.one_double_multiple hp hq (Both.strong w ha) hy' ht' hn').2
  have hv := ChamberInputs.Other.nonpos hp (w.change.equilibrium hm') hy'
    (by rcases hr with h|h;exacts [.inr h.2.1.le,.inl h.2.1.le])
  rw [w.trace,hγ,div_le_iff₀ hr₀,zero_mul] at hv
  have hg : 0<(1+2*p.q)*p.g := by
    change 0 < (1+2*(chart p).q)*(chart p).g
    rw [w.prod];exact mul_pos hr₀ (w.hr.trans w.hrs)
  have hD : 0<p.d := by
    change 0 < (chart p).d
    rw [w.sum];exact mul_pos (neg_pos.mpr hb) (add_pos w.hr (w.hr.trans w.hrs))
  have hx := Secant.partner ha hq hD hb hg hm hz hy hn hd hd' hv
  have hneg : n.2<0 := by
    by_contra! hny
    have hh : 0<n.2 := hny.lt_of_ne (by
      intro e
      have hu := congrArg Prod.snd hz
      exact (right_ne_zero_of_mul hg.ne') (by simpa [vel,hom,Raw.make,←e] using hu))
    have hz' := hz
    rw [←field_eval,spec] at hz'
    have hh' : 0<(w.change.map n).2 := by rw [w.ordinate];exact div_pos hh w.hr
    have hT : 0<w.params.field.trace (w.change.map n) := by
      rw [w.trace,←spec,field_trace];exact div_pos hx hr₀
    exact hn' (ChamberInputs.Flank.unique hp hq (Both.strong w ha)
      (w.change.equilibrium hm') hy' ht' (w.change.equilibrium hz') hh' hT)
  have hi := Secant.below_focus hm hz hy (hneg.trans hy) hf ha
  obtain ⟨hq,hk,hu,_⟩ := hr.resolve_right (fun h => hi.not_gt h.1)
  refine ⟨hq,hneg,hv.lt_of_ne ht,hx,?_,hu⟩
  rw [w.ordinate] at hk
  exact (div_lt_div_iff_of_pos_right w.hr).mp hk
end Chambers.Tests