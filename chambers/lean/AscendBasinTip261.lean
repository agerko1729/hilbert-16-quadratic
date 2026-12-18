import AscendBasinSlant261
import AscendBasinPush261

/-! A pointwise bound on the weighted pressure
difference along a closed return. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles Joint
variable {m : Maps} {p : Params} {D : Point → ℝ} {u : Point} {v : ℝ}

def share (p : Params) (v : ℝ) := v/(p.A+v)
def part (p : Params) (v : ℝ) := share p v * (1-2*p.q-share p v)

theorem Area.part (h : Area p) (hv : Crash p v) :
    0<Basin.part p v ∧ Basin.part p v<share p v := by
  have he : 0<share p v := div_pos hv.low (add_pos h.pos hv.low)
  have hh : share p v<1/3 := (div_lt_iff₀ (add_pos h.pos hv.low)).mpr (by
    linarith only [h.large,hv.high])
  unfold Basin.part
  constructor
  · exact mul_pos he (by linarith only [h.high,hh])
  linarith only [mul_pos he (show 0<2*p.q+share p v by linarith only [he,hv.positive])]

theorem Area.ceiling_tip (h : Area p) (hv : 0<v) {z : Plane}
    (he : z.1≤W p v+W p v*(z.2+v)) :
    share p v*p.field.trace z≤1+z.2 := by
  have hr : 1+z.2-share p v*p.field.trace z=
      share p v*(1+2*p.q)*(W p v+W p v*(z.2+v)-z.1) := by
    rw [W_val]
    unfold share Params.t Params.field Field.trace Poly.dx Poly.dy
    have := h.bank.ne'
    have := (add_pos h.pos hv).ne'
    field_simp;ring
  apply sub_nonneg.mp
  rw [hr]
  exact mul_nonneg (mul_pos (div_pos hv (add_pos h.pos hv)) h.bank).le (sub_nonneg.mpr he)

theorem Area.upper_tip (hp : Area p) (hv : Crash p v) (h : Joint.Regular m p D u)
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

end Chambers.Ascend.Basin
