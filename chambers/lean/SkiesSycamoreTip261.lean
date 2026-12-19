import SkiesYewPressure261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles Joint
open Variation (κ b₀)
variable {m : Maps} {p : Params} {D : Point → ℝ} {u : Point} {v : ℝ}

structure WitnessRoot (p:Params) (v:ℝ):Prop where
  low:0<v
  high:v<1
  zero:p.R (-v)=0
theorem Area.witness_tip (hp : Area p) (hv : WitnessRoot p v) (h : Joint.Regular m p D u)
    (hu : u.2=base p) (hz : D u=0) {t : ℝ} (ht : t∈Icc 0 (m.time u)) :
    share p v*p.field.trace (m.run u t)≤1+(m.run u t).2 := by
  have h₀ : m.run u 0=m.sec u := h.start.self_of_nhds
  have hd (t : ℝ) (ht : t∈Icc 0 (m.time u)) := h.solution ht
  rw [hu,original] at hd
  obtain ⟨g,hg,hpr,he,hr⟩ := Field.extend_closed h.period_pos (h.closed hz) hd
  have hs : g 0=m.sec u := (he ⟨le_rfl,h.period_pos.le⟩).trans h₀
  have hm : ∃ s t,g s≠g t := by
    by_contra! hn
    have hc : g=fun _ => m.sec u := funext fun s => (hn s 0).trans hs
    have ha := hg 0
    rw [hc] at ha
    have hh := h.orientation
    have hp₀ : p.field.eval (m.sec u)=0 := ha.unique (hasDerivAt_const _ _)
    rw [Maps.normal,hu,original,hp₀] at hh
    simp [wedge] at hh
  let L : Loop p.field := ⟨g,hg,hm,m.time u,h.period_pos,hpr⟩
  have hy (s : ℝ) : 0<(L.z s).2 := by
    obtain ⟨r,hu',hz'⟩ := hr ▸ (mem_range_self s : g s∈Set.range g)
    change 0<(g s).2
    rw [←hz']
    exact h.upper _ ⟨hu'.1,hu'.2.le⟩
  rw [←he ht]
  apply hp.ceiling_tip hv.low
  exact hp.limit_tip hv.low hv.zero (hp.pivot_pos hv.low).le (hp.line hv.low hv.high) L hy t


theorem witness_comparison (h : Regular m p D u) (hp : Area p) (hc : WitnessRoot p v)
    (hu : u.2=base p) (hz : D u=0) (hr : Motion.col D rad u=0) :
    (b₀ p+κ p*share p v)*Motion.col D bias u≤Motion.col D (Joint.pure p) u := by
  let F := p.field
  let b := Variation.B p
  let H := share p v
  let q := compete p H
  let z := m.run u
  let w := m.weight p u
  let X := fun t => w t*(κ p*H*(z t).2-(wedge (F.eval (z t)) (m.column u q t)+
    wedge (F.eval (z t)) (z t)/(1+p.A)+b.eval (z t)))
  have hd (t : ℝ) (ht : t∈Icc 0 (m.time u)) :
      HasDerivAt X (w t*κ p*(z t).2*(1+(z t).2-H*F.trace (z t))) t := by
    have dc := h.columnD ht q
    have hs := h.solution ht
    have hw := h.weightD ht
    rw [hu,original] at dc hs hw
    have hh' : HasDerivAt z (Retention.jac F (z t) (z t)+(F.eval (z t)-Retention.jac F (z t) (z t))) t :=
      hs.congr_deriv (by dsimp [F,z];abel)
    have ha := Retention.variation_rate F hs dc
    have hb := (Retention.variation_rate F hs hh').div_const (1+p.A)
    have hh : HasDerivAt (fun t => b.eval (z t)) (b.dx (z t)*(F.eval (z t)).1+b.dy (z t)*(F.eval (z t)).2) t :=
      (Retention.field_rate ⟨b,b⟩ hs).fst
    have hy : HasDerivAt (fun t => (z t).2) (F.eval (z t)).2 t := hs.snd
    apply (hw.fun_mul ((hy.const_mul (κ p*H)).fun_sub ((ha.fun_add hb).fun_add hh))).congr_deriv
    have he := identity hp H (z t)
    dsimp only [w,z,q,F,b] at he ⊢
    linear_combination -m.weight p u t*he
  have hk : 0≤κ p := div_nonneg (neg_nonneg.mpr hp.R_A) hp.pos.le
  have hm : MonotoneOn X (Icc 0 (m.time u)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro t ht
    have ha := interior_subset ht
    rw [(hd t ha).deriv]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hk) (h.upper t ha).le)
      (sub_nonneg.mpr (hp.witness_tip hc h hu hz ha))
  have he := hm (left_mem_Icc.mpr h.period_pos.le) (right_mem_Icc.mpr h.period_pos.le) h.period_pos.le
  have h₀ : m.run u 0=m.sec u := h.start.self_of_nhds
  simp only [X,z,w,h.terminal hz q,h.closed hz,Regular.weight_zero,
    weighted_unit h hz hr,h₀,one_mul,hu,original] at he
  have hv : 0≤Motion.col D q u*m.normal p u := by
    unfold Motion.col Maps.normal
    rw [hu,original]
    unfold F wedge at he
    unfold wedge
    dsimp at he ⊢
    linarith only [he]
  have hy := nonneg_of_mul_nonneg_left hv h.orientation
  simpa [Motion.col,q,H,compete] using hy

end Chambers.Ascend.Basin

