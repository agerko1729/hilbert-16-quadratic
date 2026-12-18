import AscendClockSection261
import AscendClockPush261

/-! A common regular family for the two pressure columns
and the independent horizontal shear. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Joint
open FourCycles
open Variation (point Input OnSection Germ)
variable {p : Params} {a : Base → Plane} {x : ℝ}

def read (p : Params) (s : Point) : Input :=
  let b := (s.2.1-p.A)/p.direction.A
  (s.1,b,s.2.2.2-p.j-b*p.direction.j)

theorem read_reg (p : Params) : ContDiff ℝ 2 (read p) := by unfold read;fun_prop

theorem read_chart (hp : p.direction.A≠0) (s : Input) : read p (chart p s)=s := by
  simp [read,chart,base,Params.vary,hp]
  ext <;> simp;ring

structure Agrees (p : Params) (m : Maps) (n : Variation.Maps) : Prop where
  time : ∀ u, m.time (chart p u)=n.time u
  sec : ∀ u, m.sec (chart p u)=n.sec u
  run : ∀ u t, m.run (chart p u) t=n.run u t

theorem Agrees.weight {m n} (h : Agrees p m n) (u : Input) (t : ℝ) :
    m.weight p (chart p u) t=n.weight p u t := by
  simp only [Maps.weight,Variation.Maps.weight,chart_fit,h.run]

theorem Agrees.normal {m n} (h : Agrees p m n) (u : Input)
    (hm : DifferentiableAt ℝ m.sec (chart p u)) (hn : DifferentiableAt ℝ n.sec u) :
    m.normal p (chart p u)=n.normal p u := by
  have hd : HasDerivAt (fun t => chart p (t,u.2)) rad u.1 :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const u.1 (base (p.vary u.2)))
  have he : HasDerivAt (fun t => (t,u.2)) Variation.radial u.1 :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have hh := hm.hasFDerivAt.comp_hasDerivAt u.1 hd
  simp only [Function.comp_def,h.sec] at hh
  have hg := hh.unique (hn.hasFDerivAt.comp_hasDerivAt u.1 he)
  simp only [Maps.normal,Variation.Maps.normal,Maps.tangent,Variation.Maps.tangent,h.sec,chart_fit,hg]

structure Bundle (p : Params) (a : Base → Plane) (x : ℝ) where
  m : Maps
  r : Regular m p (gapD p a) (loc p x)
  s : OnSection p (gapD p a ∘ chart p) x
  matchAt : Agrees p m s.maps

theorem Raw.bundle (v : Raw p a x) (hp : ChamberClock.admissible p)
    (hA : p.direction.A≠0) (hoff : (a (base p)).2≠p.A) : Nonempty (Bundle p a x) := by
  let g := v.germ hoff
  obtain ⟨L,hT,hL⟩ := g.loop
  have ht : g.T=v.T := by simp [Germ.T,g,Raw.germ,Raw.T]
  have hu : g.start=v.start := by simp [Germ.start,g,Raw.germ,Raw.start]
  obtain ⟨w⟩ := window v (hT.trans ht) (hL.trans hu)
  have hv : g.start.2≠p.A := by rw [hu];simpa [Raw.start,sect,loc,launch] using hoff
  obtain ⟨c⟩ := ChamberClock.crossing (w.restrict hoff) hv hp
  let s := ChamberClock.copy.FourCycles.Variation.Germ.Window.Crossing.onSection c hp
  have h₀ : read p (loc p x)=point x 0 := by rw [←chart_point,read_chart hA]
  let d : Window.Section w :=
    ⟨c.s,c.positive,c.before.trans_eq ht,c.τ ∘ read p,
      by rw [Function.comp_apply,h₀,c.time_eq],
      (h₀.symm ▸ c.smooth).comp _ (read_reg p).contDiffAt⟩
  have hτ (u : Input) : d.τ (chart p u)=c.τ u := by simp [d,read_chart hA]
  have hm : Agrees p d.maps c.maps := by
    constructor
    · intro u
      simp only [Window.Section.maps,Germ.Window.Crossing.maps,Raw.germ,Function.comp_apply]
      rw [←chart_next,hτ,hτ]
    · intro u
      change w.flow (d.τ (chart p u),chart p u)=w.flow (c.τ u,chart p u)
      rw [hτ]
    · intro u t
      change w.flow (t+d.τ (chart p u),chart p u)=w.flow (t+c.τ u,chart p u)
      rw [hτ]
  have hn := hm.normal (point x 0) (by rw [chart_point];exact d.chart.differentiableAt (by norm_num))
    (c.chart.differentiableAt (by norm_num))
  rw [chart_point] at hn
  exact ⟨⟨_,d.regular hp (hn.trans_gt s.regular.orientation),s,hm⟩⟩

end Chambers.Ascend.Joint