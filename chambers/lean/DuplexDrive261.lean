import DuplexLocal261

/-! Strict unfolding in the intercept and in the opposite
direction along the strictly positive horizontal drive. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Fence.Two
open FourCycles (Params rayReturn)
open FourCycles.One.Stable (Cross Drive)
open FourCycles.Confinement (delta_eq)
open Ascend.Motion (col col_reg)
variable {p : Params} {m w : Plane} {r : ℝ}
abbrev Volume := ℝ × Plane

theorem Branch.drive (a : Branch p w m) (h : Last p w) (ht : Touch (slide p w) m r)
    {g : Drive} {b : ℝ → Plane} {v : Plane} (hb : b 0=w)
    (hs : AnalyticAt ℝ b 0) (he : HasDerivAt b v 0)
    (hg : ∀ y,0<g.eval y) (hu : ∀ t,slide p (b t)=g.shift (slide p w) t) :
    0<col a.D (0,v) (r,w) := by
  let n := a.mark ∘ b
  have hn : n 0=m := by simp [n,hb,a.at_w]
  have hr : AnalyticAt ℝ n 0 := by
    have hv : AnalyticAt ℝ a.mark (b 0) := by rw [hb];exact a.reg
    exact hv.comp hs
  have hG : Cross (g.shift (slide p w) 0) (n 0) r := by simpa [hn] using ht.1
  have hR : deriv (rayReturn (g.shift (slide p w) 0).field (n 0)) r=1 := by
    rw [Drive.zero,hn];exact sub_eq_zero.mp ((delta_eq ht.1.ray ht.1.zero).symm.trans ht.2)
  have hv := g.increases (p:=slide p w) hr ⟨h.A,h.q⟩ (fun y _ => hg y) hG hR
  have hd := ((a.smooth ht.1).1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    0 ((hasDerivAt_const 0 r).prodMk he) (by rw [hb])).deriv
  have eq : (a.D ∘ (fun t => (r,b t)))=(fun t => g.gap (slide p w) n (t,r)) := by
    funext t
    change σ (slide p (b t)) (n t) r=_
    rw [hu];rfl
  rw [eq] at hd
  rw [hd] at hv;exact hv

theorem Branch.signs (a : Branch p w m) (h : Last p w) (ht : Touch (slide p w) m r) :
    col a.D (0,1,0) (r,w)<0 ∧ 0<col a.D (0,0,1) (r,w) := by
  have hv : 0<col a.D (0,-1,0) (r,w) := by
    apply a.drive h ht (b:=fun t => (w.1+ -t,w.2)) (g:=motor p) (by simp)
    · apply ContDiffAt.analyticAt;fun_prop
    · exact ((hasDerivAt_id' 0).neg.const_add w.1).prodMk (hasDerivAt_const 0 w.2)
    · exact h.toStart.drive
    intro t;rw [step_t,neg_neg]
  rw [show ((0,-1,0):Volume)= -(0,1,0) by simp,col,map_neg] at hv
  refine ⟨neg_pos.mp hv,?_⟩
  apply a.drive h ht (b:=fun t => (w.1,w.2+t)) (g:=⟨0,0,1⟩) (by simp)
  · apply ContDiffAt.analyticAt;fun_prop
  · exact (hasDerivAt_const 0 w.1).prodMk ((hasDerivAt_id' 0).const_add w.2)
  · simp [Drive.eval]
  intro t;rw [bump];simp [rise,Drive.shift]
end Chambers.Fence.Two