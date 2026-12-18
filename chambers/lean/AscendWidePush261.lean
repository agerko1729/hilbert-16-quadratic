import AscendStraight261
import AscendWideWindow261

/-! The horizontal constant increases the return level at any
multiple upper crossing, including at a weak mark. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.WideLast
open FourCycles One.Stable Motion Confinement
variable {p : Params} {E : ℝ} {h : WideLast p E} {a : Base → Plane} {x : ℝ}

theorem push (ha : a h.u=h.src) (hs : AnalyticAt ℝ a h.u)
    (hc : Cross h.chart h.src x) (hd : col (h.D a) rad (x,h.u)=0) :
    0<col (h.D a) bias (x,h.u) := by
  have hh := (physical ha hs hc.ray).1.differentiableAt
  rw [←radial hh,d_eq,ha] at hd
  change deriv (Confinement.delta h.chart.field h.src) x=0 at hd
  rw [delta_eq hc.ray hc.zero] at hd
  let g : Drive := ⟨0,0,1⟩
  let b (t : ℝ) := (glide bias ((x,h.u),t)).2
  have hb : b 0=h.u := by simp [b]
  have hb' : AnalyticAt ℝ b 0 := by
    apply ContDiffAt.analyticAt
    unfold b glide
    fun_prop
  let m := a ∘ b
  have hm : m 0=h.src := by simp [m,hb,ha]
  have hr : AnalyticAt ℝ m 0 := by rw [←hb] at hs;exact hs.comp hb'
  have hshift (t : ℝ) : g.shift h.chart t=fit p (b t) := by
    simp [g,Drive.shift,chart,b,glide,bias,fit]
  have hg : Cross (g.shift h.chart 0) (m 0) x := by simpa [hm]
  have he : deriv (rayReturn (g.shift h.chart 0).field (m 0)) x=1 := by
    rw [Drive.zero,hm];exact sub_eq_zero.mp hd
  have hv := g.increases (p:=h.chart) hr ⟨h.range.pos,h.range.left⟩ (by simp [Drive.eval,g]) hg he
  rw [←glide_D bias hh]
  have eq : (fun t => h.D a (glide bias ((x,h.u),t)))=(fun t => g.gap h.chart m (t,x)) := by
    funext t
    rw [Drive.gap,hshift]
    change Confinement.delta (fit p (b t)).field (m t) (x+t*0)=_
    simp
  rwa [eq]

end Chambers.Ascend.WideLast
