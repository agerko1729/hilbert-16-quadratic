import AscendBasinWeight261

/-! Corrected pressure is nondecreasing on the rising and
falling legs alike, and not constant on a neutral circuit of the return. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles Joint
variable {m : Maps} {p : Params} {D : Point → ℝ} {u : Point}

private theorem rate_zero {s : Set ℝ} {f : ℝ → ℝ} {b x d : ℝ}
    (he : EqOn f (fun _ => b) s) (hc : UniqueDiffOn ℝ s) (hx : x∈s) (hd : HasDerivAt f d x) : d=0 := by
  have hb : HasDerivWithinAt f 0 s x := (hasDerivWithinAt_const x s b).congr he (he hx)
  exact (hd.hasDerivWithinAt.derivWithin (hc x hx)).symm.trans (hb.derivWithin (hc x hx))

theorem pressure_gain (h : Joint.Regular m p D u) (hp : Mark p) (hu : u.2=base p) :
    liftPressure m p u 0 < liftPressure m p u (m.time u) := by
  let f := liftPressure m p u
  let T := m.time u
  have ht : 0<T := h.period_pos
  have h₀ : (0:ℝ)∈Icc 0 T := ⟨le_rfl,ht.le⟩
  have hT : T∈Icc 0 T := ⟨ht.le,le_rfl⟩
  have hd (t : ℝ) (ht : t∈Icc 0 T) := lift_D h hp.toArea.toIndex hu ht
  have hm : MonotoneOn f (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro t ht
    have hb := interior_subset ht
    rw [(hd t hb).deriv]
    by_cases he : (m.run u t).2=p.A
    · rw [he];simp [Params.h]
    exact (mul_pos (Real.exp_pos _) (pressure_pos hp.toArea (h.upper t hb) he)).le
  by_contra! hn
  have hc : EqOn f (fun _ => f 0) (Icc 0 T) := fun _ ht =>
    le_antisymm ((hm ht hT ht.2).trans hn) (hm h₀ ht ht.1)
  have hy : EqOn (fun t => (m.run u t).2) (fun _ => p.A) (Icc 0 T) := by
    intro t hz
    by_contra he
    have hx := rate_zero hc (uniqueDiffOn_Icc ht) hz (hd t hz)
    exact (mul_pos (Real.exp_pos _) (pressure_pos hp.toArea (h.upper t hz) he)).ne' hx
  have hv := rate_zero hy (uniqueDiffOn_Icc ht) h₀ (h.solution h₀).snd
  have hz : m.run u 0=m.sec u := h.start.self_of_nhds
  have hw : (m.sec u).2=p.A := hz ▸ hy h₀
  rw [hu,original,hz,p.field_eval] at hv
  change (m.sec u).1*(m.sec u).2+p.A/(1+2*p.q)=0 at hv
  rw [hw,div_eq_mul_inv] at hv
  have hx : (m.sec u).1= -p.t := by
    apply mul_right_cancel₀ hp.toArea.pos.ne'
    unfold Params.t
    linarith only [hv]
  have he : m.sec u=vertex p := Prod.ext hx hw
  have hh := h.orientation
  rw [Maps.normal,hu,original,he,hp.zero] at hh
  simp [wedge] at hh

theorem strict_bias (h : Joint.Regular m p D u) (hp : Mark p) (hu : u.2=base p)
    (hz : D u=0) (hr : Motion.col D rad u=0) : 0<Motion.col D bias u := by
  have he := pressure_gain h hp hu
  have h₀ : m.run u 0=m.sec u := h.start.self_of_nhds
  simp only [liftPressure,h.terminal hz bias,h.closed hz,Joint.Regular.weight_zero,
    weighted_unit h hz hr,h₀,one_mul,hu,original] at he
  have hv : 0<Motion.col D bias u*m.normal p u := by
    unfold Motion.col Maps.normal
    rw [hu,original]
    unfold wedge at he ⊢
    dsimp at he ⊢
    linarith only [he]
  exact pos_of_mul_pos_left hv h.orientation.le

theorem push {a : Base → Plane} {x : ℝ} (h : Mark p) (hs : AnalyticAt ℝ a (base p))
    (hc : One.Stable.Cross p (a (base p)) x)
    (hr : Motion.col (gapD p a) rad (x,base p)=0) : 0<Motion.col (gapD p a) bias (x,base p) := by
  have h₀ : gapD p a (loc p x)=0 := sub_eq_zero.mpr hc.fix
  obtain ⟨w⟩ := raw hs hc.pos hc.zero hc.ray h₀
  obtain ⟨m,hm⟩ := w.regular h.range
  exact strict_bias hm h rfl h₀ hr

end Chambers.Ascend.Basin
