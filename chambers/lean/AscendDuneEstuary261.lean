import AscendDunePair261
import SctAlone261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}


open FourCycles (DoubleParams)
open Tests (spec chart)
variable {d : DoubleParams}

theorem high (hp : d.regular) (hq : 0<d.q) (hk : d.q<1) (hv : River d.chart)
    (he : d.field.eval m=0) (hy : 0<m.2) (ht : d.field.trace m<0)
    (g : d.Graph m.2) : d.K<m.2 := by
  have hl : 1≤m.2 := by
    by_contra! hn
    have hj := (g.low_obstruction hp hq hk hn).2.1
    have hd : d.R d.K<0 := hv.upper hy (hn.trans hp.1) g.R_mark.le
    exact (div_pos (neg_pos.mpr hd) (sub_pos.mpr hp.1)).not_gt hj
  rw [ChamberInputs.Other.trace hp he hy,div_lt_iff₀ hy,zero_mul,neg_neg_iff_pos] at ht
  exact sub_pos.mp (pos_of_mul_pos_right ht (sub_nonneg.mpr hl))

theorem both_pure (h : Pure p.make) (w : (chart p).BothRoots) : River w.params.chart := by
  have he := Pure.pull (Tests.Both.push w).inverse (h.scale w.change.nz)
  intro z hz
  change w.params.field.eval z=0 at hz
  change 0<w.params.field.det z
  rw [←Perturb.field_coefficients w.params.field,field_det]
  exact he z (by rw [←field_eval,Perturb.field_coefficients,hz])

theorem west (hq : 0<p.q) (hk : p.q<1) (hb : p.B<0) (hg : 0<p.g)
    (hm : vel p.make m=0) (hy : 0<m.2) {K : Set Plane} (hh : Binest.Circle p.make m K)
    (hv : Pure p.make) :
    (tr p.make m<0 → (1+2*p.q)*p.g< -p.B*m.2^2) ∧
    (0<tr p.make m → Fence.Strict (field p.make) m ∧ Tests.Narrow (field p.make) m) := by
  have hG := hh.orbit
  have hs := hh.around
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
  have hn : 0<(1+2*p.q)*p.g := by positivity
  obtain ⟨w⟩ := FourCycles.Perko.Chart.positive_pair L hl hb hn
  have hr : w.params.regular := ⟨(one_lt_div w.hr).mpr w.hrs,hq.ne',hk.ne,
    show p.q≠ -1 by linarith,w.P_ne⟩

  have ha := both_pure hv w
  have hpos : 0< -(chart p).B*w.r := mul_pos (neg_pos.mpr hb) w.hr
  rw [←field_eval,spec] at hm
  rw [←field_trace,spec]
  have hz := w.change.equilibrium hm
  have hy' : 0<(w.change.map m).2 := by rw [w.ordinate];exact div_pos hy w.hr
  constructor
  · intro ht
    have ht' : w.params.field.trace (w.change.map m)<0 := by rw [w.trace];exact div_neg_of_neg_of_pos ht hpos
    have hG := hh.orbit
    rw [spec] at hG
    obtain ⟨z,hz',hneq,⟨S,hS,hp⟩,hrange⟩ := w.change.periodic hG
    let A : FourCycles.Loop w.params.field := ⟨z,hz',hneq,S,hS,hp⟩
    obtain ⟨_,g,_⟩ := w.params.graph_of_upper hr A hy' (hrange.symm ▸ FourCycles.Conjugacy.surrounds_map w.change.map hh.around) hz
    have he := high hr hq hk ha hz hy' ht' g
    rw [w.ordinate] at he
    have ht' : w.s<m.2 := (div_lt_div_iff_of_pos_right w.hr).mp he
    have he : (1+2*p.q)*p.g= -p.B*w.r*w.s := w.prod
    rw [he,mul_assoc,pow_two]
    exact mul_lt_mul_of_pos_left (mul_lt_mul (w.hrs.trans ht') ht'.le (w.hr.trans w.hrs) hy.le) (neg_pos.mpr hb)
  intro ht
  have ht' : 0<w.params.field.trace (w.change.map m) := by rw [w.trace];exact div_pos ht hpos
  have hc : ContDiff ℝ 3 w.change.map := by
    change ContDiff ℝ 3 (fun z : Plane => w.matrix.apply z+0)
    unfold FourCycles.Perko.Mat.apply;fun_prop
  have he : Fence.Strict w.params.field (w.change.map m) := by
    rcases le_or_gt w.params.L 0 with hL|hL
    · exact Fence.double_source hr hq hk hL hz hy' ht'
    exact Sct.middle_strict hr hq hk hL hz hy' ht'.le fun x hx hy _=>ha.single hx hz hy hy'
  have hf := Fence.Strict.pull w.change (inv_pos.mpr hpos) hc he
  exact ⟨hf,hf.subsingle hy⟩
end Chambers.Ascend.Dune
