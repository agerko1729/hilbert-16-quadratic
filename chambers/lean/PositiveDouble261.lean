import BothClean261
import OtherMark261
import PositiveFence261

/-! Strict contraction for an upper source if the damping has two
    positive roots and there is only one angular direction. -/
open Set
noncomputable section
namespace Chambers.Fence
open FourCycles (DoubleParams Conjugacy ReturnAt Surrounds Field)
open Chambers.Offset (Raw)
open Chambers.Tests (chart)
variable {p : Raw} {m : Plane} {G : Set Plane} {P : ℝ → ℝ} {x : ℝ}

def Strict (F : Field) (a : Plane) :=
  ∀ H, Surrounds H a → ∀ P x, ReturnAt F H P x → deriv P x < 1

theorem Strict.clean {F : Field} (h : Strict F m) : Tests.Clean F m :=
  fun _ hG _ _ hP => (h _ hG _ _ hP).ne

theorem Strict.pull {F H : Field} (u : Conjugacy F H)
    (hs : 0 < u.scale) (hc : ContDiff ℝ 3 u.map)
    (h : Strict H (u.map m)) : Strict F m := by
  intro G hs' P x hp
  obtain ⟨Q,hQ,he⟩ := u.returnAt hp hc
  rcases he with ⟨_,rfl⟩|⟨hv,_⟩
  · exact h _ (Conjugacy.surrounds_map u.map hs') _ _ hQ
  exact (hv.not_gt hs).elim

theorem double_source {v : DoubleParams} (hp : v.regular)
    (hq : 0<v.q) (hQ : v.q<1) (hl : v.L≤0)
    (he : v.field.eval m=0) (hm : 0<m.2) (ht : 0<v.field.trace m) : Strict v.field m := by
  have hb : m.2 ∈ Ioo 1 v.K := by
    exact ⟨lt_of_not_ge (fun h => ht.not_ge (ChamberInputs.Other.nonpos hp he hm (.inl h))),
      lt_of_not_ge (fun h => ht.not_ge (ChamberInputs.Other.nonpos hp he hm (.inr h)))⟩
  intro G hG P x hP
  obtain ⟨t,ht,z,hz,hper,e,hno,hder⟩ := hP.multiplier
  let L : FourCycles.Loop v.field := ⟨z,hz,⟨t/2,0,hno _ ⟨by linarith,by linarith⟩⟩,t,ht,hper⟩
  obtain ⟨s,g,_,hg⟩ := v.graph_of_upper hp L hm (e.symm ▸ hG) he
  have h' := DoubleParams.span_integral_eq s hno
  rw [hder,←Real.exp_zero,Real.exp_lt_exp]
  exact (hg.trans h').symm.trans_lt (g.middle_attracts hp hq hQ hb (.inr hl))

theorem Oval.neg_strict (h : Oval p) (hb : p.B<0) (he : vel p.make m=0)
    (hm : 0<m.2) (ht : 0<tr p.make m) : Strict (field p.make) m := by
  rw [←field_eval,Tests.spec] at he
  rw [←field_trace,Tests.spec] at ht
  rw [Tests.spec]
  intro G hs P x hP
  obtain ⟨z,hz,hz',⟨T,hT,hper⟩,e⟩ := hP.1
  let L : FourCycles.Loop (chart p).field := ⟨z,hz,hz',T,hT,hper⟩
  have hl : ∀ t, 0 < (L.z t).2 := by
    rcases FourCycles.Perko.Chart.half_plane L with hl|hl
    · exact hl
    obtain ⟨s,hs⟩ := (FourCycles.Perko.Chart.frame.surrounds_level
      (show Surrounds (range L.z) m from e.symm ▸ hs)).2
    simp only [FourCycles.Perko.Chart.height] at hs
    exact ((hl s).not_gt (hm.trans hs)).elim
  have hn : 0<(1+2*p.q)*p.g := mul_pos (by linarith only [h.lo]) h.offset
  obtain ⟨w⟩ := FourCycles.Perko.Chart.positive_pair L hl hb hn
  have hw : w.params.regular := ⟨(one_lt_div w.hr).mpr w.hrs,h.lo.ne',h.hi.ne,
    by change p.q≠ -1;linarith only [h.lo],w.P_ne⟩
  have hg := w.params.L_neg hw (Tests.Both.strong w h.gap)
  have hpos : 0< -(chart p).B*w.r := mul_pos (neg_pos.mpr hb) w.hr
  have ht' : 0<w.params.field.trace (w.change.map m) := by rw [w.trace];exact div_pos ht hpos
  have hy : 0<(w.change.map m).2 := by rw [w.ordinate]; exact div_pos hm w.hr
  have hc : ContDiff ℝ 3 w.change.map := by
    change ContDiff ℝ 3 (fun z : Plane => w.matrix.apply z+0)
    unfold FourCycles.Perko.Mat.apply;fun_prop
  exact Strict.pull w.change (inv_pos.mpr hpos) hc
    (double_source hw h.lo h.hi hg.le (w.change.equilibrium he) hy ht') _ hs _ _ hP

end Chambers.Fence
