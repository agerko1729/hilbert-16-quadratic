import OvalSecondary261
open Set
noncomputable section
namespace Chambers.Fence
open FourCycles (ReturnAt Surrounds)
open Offset (Raw)
open Tests (chart)
variable {p : Raw} {m : Plane}

theorem Oval.roots (h : Oval p) (hb : p.B<0) (hm : 0<m.2) (ha : Carries p m) :
    Nonempty (chart p).BothRoots := by
  obtain ⟨_,⟨z,hz,hz',⟨T,hT,hper⟩,rfl⟩,hs⟩ := ha
  let L : FourCycles.Loop (chart p).field := ⟨z,hz,hz',T,hT,hper⟩
  have hl : ∀ t, 0 < (L.z t).2 := by
    rcases FourCycles.Perko.Chart.half_plane L with hl|hl
    · exact hl
    obtain ⟨s,hs⟩ := (FourCycles.Perko.Chart.frame.surrounds_level (L:=L) hs).2
    simp only [FourCycles.Perko.Chart.height] at hs
    exact ((hl s).not_gt (hm.trans hs)).elim
  exact FourCycles.Perko.Chart.positive_pair L hl hb (mul_pos (show 0<1+2*p.q by linarith only [h.lo]) h.offset)

structure Wing (p : Raw) (m : Plane) : Prop extends Oval p where
  west : p.B<0
  high : 0<m.2
  station : (chart p).field.eval m=0
  sink : (chart p).field.trace m<0
  orbit : Carries p m

namespace Wing
variable (h : Wing p m)
include h
theorem roots : Nonempty (chart p).BothRoots := h.toOval.roots h.west h.high h.orbit

variable (w : (chart p).BothRoots)
theorem regular : w.params.regular := ⟨(one_lt_div w.hr).mpr w.hrs,h.lo.ne',h.hi.ne,
    by change p.q≠ -1;linarith only [h.lo],w.P_ne⟩
theorem short : w.params.L<0 := w.params.L_neg (h.regular w) (Tests.Both.strong w h.gap)
theorem scale : 0<w.change.scale := inv_pos.mpr (mul_pos (neg_pos.mpr h.west) w.hr)
theorem trace : w.params.field.trace (w.change.map m)<0 := by
  rw [w.trace]
  exact div_neg_of_neg_of_pos h.sink (mul_pos (neg_pos.mpr h.west) w.hr)
theorem north : 0<(w.change.map m).2 := by rw [w.ordinate];exact div_pos h.high w.hr
theorem top : w.params.field.eval (w.change.map m)=0 := w.change.equilibrium h.station

theorem image_graph : Nonempty (FourCycles.DoubleParams.Graph w.params (w.change.map m).2) := by
  obtain ⟨G,hG,hs⟩ := h.orbit
  obtain ⟨z,hz,hn,⟨T,hT,hper⟩,e⟩ := w.change.periodic hG
  let L : FourCycles.Loop w.params.field := ⟨z,hz,hn,T,hT,hper⟩
  have hs := FourCycles.Conjugacy.surrounds_map w.change.map hs
  obtain ⟨_,g,_,_⟩ := w.params.graph_of_upper (h.regular w) L (h.north w) (e.symm ▸ hs) (h.top w)
  exact ⟨g⟩
theorem beyond : w.params.K<(w.change.map m).2 :=
  ChamberInputs.positive_high (h.regular w) h.lo h.hi (h.short w) (h.top w)
    (h.north w) (h.trace w) (Classical.choice (h.image_graph w))
theorem right : w.s<m.2 := by
  have hu := h.beyond w
  rw [w.ordinate] at hu
  exact (div_lt_div_iff_of_pos_right w.hr).mp hu

theorem margin : w.params.L+w.params.U*w.params.b 1 w.params.K<0 := by
  by_cases he : 0<w.params.U
  · obtain ⟨g⟩ := h.image_graph w
    have hl := g.exterior_threshold (h.regular w) (show -1<p.q by linarith only [h.lo]) h.hi
      he (h.short w).le (h.beyond w)
    have hn : ¬w.params.q<0 := h.lo.not_gt
    have hk := (h.regular w).1
    have hp := (zero_lt_one.trans hk)
    have ha : w.params.Ψ₁ w.params.s w.params.K =
        w.params.K * (w.params.L + w.params.U*w.params.b 1 w.params.K) := by
      have hv := sub_pos.mpr hk
      simp [FourCycles.DoubleParams.Ψ₁,FourCycles.DoubleParams.ψ₁,FourCycles.DoubleParams.s,hn,
        FourCycles.DoubleParams.b,FourCycles.DoubleParams.k]
      field_simp;ring
    rw [ha] at hl
    exact neg_of_mul_neg_right hl hp.le
  have hr := (h.regular w).1
  exact add_neg_of_neg_of_nonpos (h.short w) (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt he)
    (w.params.b_pos h.lo h.hi (zero_lt_one.trans hr) zero_lt_one hr.ne').le)
end Wing
end Chambers.Fence
