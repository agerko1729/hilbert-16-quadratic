import RootsPeak261
import RootsPath261

/-! Connect all feasible rows of like sign by a continuous
choice of large coefficients above the nodal threshold. -/
open Set
noncomputable section
namespace Chambers.FourRoots.Row
open Chambers.Affine Chart Duet.Hyper
variable {w z : Row} {W : ℝ → Row} {u : ℝ → ℝ} {t : ℝ}

theorem Motion.raise (h : Motion W t) (hu : ContinuousAt u t) :
    Motion (fun t => (W t).raise (u t)) t := ⟨hu,h.a,h.x,h.u,h.y,h.v⟩

theorem Motion.shift (h : Motion W t) (hn : (W t).a ≠ 0) (hu : ContinuousAt u t) :
    ContinuousAt (fun t => (W t).form (u t)) t := by
  have hc : Continuous (fun v : Coeff × ℝ => Tilt.move v.1 v.2) :=
    SaddleForm.left_cont continuous_fst (by unfold Tilt.matrix; fun_prop)
  exact hc.continuousAt.comp (f:=fun r => ((W r).base,u r)) ((h.field hn).prodMk hu)

theorem Motion.low (h : Motion W t) (hn : (W t).a ≠ 0) :
    ContinuousAt (fun t => (W t).nodal) t := by
  have hc : ContinuousAt (fun t => (W t).left) t := by
    obtain ⟨hk,ha,hx,hu,hy,hv⟩ := h
    unfold left T P; fun_prop
  exact h.shift hn (hc.div h.a hn)

theorem Motion.peak (h : Motion W t) (hn : (W t).A ≠ 0) : Motion (fun t => (W t).peak) t := by
  have hc : ContinuousAt (fun t => (W t).H) t := by
    obtain ⟨hk,ha,hx,hu,hy,hv⟩ := h
    unfold H A B D P R; fun_prop (disch := assumption)
  exact h.raise (hc.pow 2)

theorem Shape.rise (hw : w.Shape) (hr : w.feasible) (ht : w.k ≤ t) :
    JoinedIn U w.nodal (w.raise t).nodal := by
  have hm (u : ℝ) : Motion w.raise u := ⟨continuousAt_id,continuousAt_const,continuousAt_const,
    continuousAt_const,continuousAt_const,continuousAt_const⟩
  have he : Continuous (fun t => (w.raise t).nodal) := continuous_iff_continuousAt.mpr
    fun t => (hm t).low hw.angle
  exact Twin.interval he ht fun u hu =>
    (hw.raised (hw.high.trans_le hu.1)).low_regular (hw.ascending hr hu.1)

theorem Shape.reach_peak (hw : w.Shape) (hr : w.feasible) : JoinedIn U w.nodal w.peak.nodal := by
  rcases le_total w.k (w.H^2) with ht|ht
  · exact hw.rise hr ht
  obtain ⟨hh,hv⟩ := hw.climb (hw.space hr)
  exact (hh.rise hv ht).symm

theorem Shape.link_peak (hw : w.Shape) (hz : z.Shape) (hw' : w.room) (hz' : z.room)
    (ha : 0 < w.a*z.a) : JoinedIn U w.peak.nodal z.peak.nodal := by
  have hc (t : ℝ) : Motion (Row.line w z) t := by constructor <;> unfold Row.line Data.mix <;> fun_prop
  have hr (t : ℝ) (ht : t ∈ Icc 0 1) : (Row.line w z t).room := by
    have he := Duet.mix_pos hw' hz' ht
    unfold room Row.line Data.mix
    dsimp only; linarith only [he]
  have he : ContinuousOn (fun t => (Row.line w z t).peak.nodal) (Icc 0 1) := by
    intro t ht
    have hh := hw.line hz ha ht
    exact (((hc t).peak (hh.posA (hr t ht)).ne').low hh.angle).continuousWithinAt
  apply JoinedIn.ofLine he (by simp [Row.line,Data.mix]) (by simp [Row.line,Data.mix])
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨hh,hs⟩ := (hw.line hz ha ht).climb (hr t ht)
  exact hh.low_regular hs

def witness (a : ℝ) := (sample a).peak.nodal

def Reached (f : Coeff) := JoinedIn U f (witness 1) ∨ JoinedIn U f (witness (-1))

theorem Reached.along {f g : Coeff} (h : Reached g) (hj : JoinedIn U f g) : Reached f :=
  h.imp (fun h => hj.trans h) (fun h => hj.trans h)

theorem Shape.reached (hw : w.Shape) (hs : w.feasible) (hf : w.form t ∈ U) (ho : Wheel.NoOrbit (w.form t))
    (hv : w.allUp t) : Reached (w.form t) := by
  have hj := (hw.toLow hs hf ho hv).trans (hw.reach_peak hs)
  have hu (a : ℝ) (ha : 0 < w.a*a) : JoinedIn U (w.form t) (witness a) := by
    exact hj.trans (hw.link_peak (sample_shape (right_ne_zero_of_mul ha.ne')) (hw.space hs)
      (by norm_num [sample,room]) ha)
  rcases lt_or_gt_of_ne hw.angle with h|h
  · exact .inr (hu (-1) (by simpa))
  exact .inl (hu 1 (by simpa))

end Chambers.FourRoots.Row