import AscendClockTube261

/-! The unmodified response and its radial derivative
in the three-parameter slice. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Joint
open Motion FourCycles Restoration
variable {D : Point → ℝ} {x : ℝ} {p : Params}

def pure (p : Params) : Point := (0,p.direction.A,p.direction.e,p.direction.j)
def ratioAt (p : Params) (D : Point → ℝ) (v : Point) (x : ℝ) :=
  col D v (loc p x) / col D bias (loc p x)
def diffAt (p : Params) (D : Point → ℝ) (v : Point) (x : ℝ) :=
  Q D (loc p x) rad v*col D bias (loc p x)-col D v (loc p x)*Q D (loc p x) rad bias

theorem col_chart (h : DifferentiableAt ℝ D (x,base p)) (u : Plane) :
    fderiv ℝ (D ∘ chart p) (x,0) (0,u)=col D (u.1 • pure p + u.2 • bias) (x,base p) := by
  let w : Point := u.1 • pure p + u.2 • bias
  let v (t : ℝ) := (x,t • u)
  have hv : HasDerivAt v (0,u) 0 := by
    have ht : HasDerivAt (fun t : ℝ => t • u) u 0 := by simpa using (hasDerivAt_id' (0:ℝ)).smul_const u
    exact (hasDerivAt_const 0 x).prodMk ht
  have he : chart p ∘ v=(fun t => (x,base p)+t • w) := by
    funext t
    ext <;> simp [chart,v,base,Params.vary,w,pure,bias] <;> ring
  have hd : HasDerivAt (chart p ∘ v) w 0 := by
    rw [he]
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add (x,base p)
  have h₀ : DifferentiableAt ℝ D (chart p (x,0)) := by simpa [chart]
  have ht := (chart_reg p).contDiffAt (x:=(x,0)) |>.differentiableAt (by norm_num)
  have h₁ :=  ((h₀.comp (x,0) ht).hasFDerivAt.comp_hasDerivAt_of_eq 0 hv (by simp [v]))
  exact h₁.unique (h.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp [chart,v]))

theorem cols (h : DifferentiableAt ℝ D (x,base p)) :
    Da (D ∘ chart p) x = col D (pure p) (x,base p) ∧
    Db (D ∘ chart p) x = col D bias (x,base p) := by
  exact ⟨by simpa [Da] using col_chart h (1,0),by simpa [Db] using col_chart h (0,1)⟩


theorem ratio_eq (h : DifferentiableAt ℝ D (loc p x)) :
    ratio (D ∘ chart p) x=ratioAt p D (pure p) x := by
  obtain ⟨ha,hb⟩ := cols h
  exact congrArg₂ (· / ·) ha hb

theorem ratio_D (h : AnalyticAt ℝ D (loc p x)) (hb : col D bias (loc p x)≠0) (v : Point) :
    HasDerivAt (ratioAt p D v) (diffAt p D v x / col D bias (loc p x)^2) x := by
  have hd (v : Point) : HasDerivAt (fun t => col D v (loc p t)) (Q D (loc p x) rad v) x :=
    col_D h ((hasDerivAt_id x).prodMk (hasDerivAt_const x (base p))) rfl
  exact (hd v).fun_div (hd bias) hb

theorem pure_D (h : AnalyticAt ℝ D (loc p x)) (hb : col D bias (loc p x)≠0) :
    HasDerivAt (ratio (D ∘ chart p)) (diffAt p D (pure p) x / col D bias (loc p x)^2) x := by
  have hc : ContinuousAt (loc p) x := by unfold loc;fun_prop
  refine (ratio_D h hb _).congr_of_eventuallyEq ?_
  filter_upwards [hc.eventually h.eventually_analyticAt] with y hy
  exact ratio_eq hy.differentiableAt

end Chambers.Ascend.Joint