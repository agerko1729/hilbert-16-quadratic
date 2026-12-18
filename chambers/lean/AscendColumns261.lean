import AscendTilt261
import AscendBranch261

/-! Conversion of the two calibrated pressure columns to the mixed
derivatives in the full three-coefficient slice. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open Motion FourCycles Restoration
open ChamberSourceVariation (ray affine)
abbrev Point := ℝ × Base
def rad : Point := (1,0)
def bias : Point := (0,0,0,1)
def Y (p : Params) : Point :=
  (0,p.direction.A,p.direction.e+max (2*p.q-1) 0*p.R p.A/p.A^2,p.direction.j)
def view (p : Params) (s : ℝ × Plane) : Point := (s.1,lane p s.2)
def gapD (p : Params) (a : Base → Plane) (s : Point) :=
  Confinement.delta (fit p s.2).field (a s.2) s.1
theorem view_eq (p : Params) (a : Base → Plane) :
    gapD p a ∘ view p = ray p (a ∘ lane p) := by
  funext s
  simp only [Function.comp_apply,gapD,view,fit_lane,ray]

variable {D : Point → ℝ} {x : ℝ} {b : Base} {p : Params} {a : Base → Plane}
theorem radial (h : DifferentiableAt ℝ D (x,b)) :
    deriv (fun t => D (t,b)) x=col D rad (x,b) :=
  (h.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x b))).deriv

theorem radial_two (h : AnalyticAt ℝ D (x,b)) :
    iteratedDeriv 2 (fun t => D (t,b)) x=Q D (x,b) rad rad := by
  have hd : deriv (fun t => D (t,b)) =ᶠ[𝓝 x] (fun s => col D rad (s,b)) := by
    have hc : ContinuousAt (fun t => (t,b)) x := by fun_prop
    filter_upwards [hc.eventually h.eventually_analyticAt] with y hy
    exact radial hy.differentiableAt
  rw [show 2=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,hd.deriv_eq]
  exact (col_D (a:=rad) h ((hasDerivAt_id x).prodMk (hasDerivAt_const x b)) rfl).deriv

theorem col_view (h : DifferentiableAt ℝ D (x,base p)) (u : Plane) :
    fderiv ℝ (D ∘ view p) (x,0) (0,u)=col D (u.1 • Y p + u.2 • bias) (x,base p) := by
  let w : Point := u.1 • Y p + u.2 • bias
  let v (t : ℝ) := (x,t • u)
  have hv : HasDerivAt v (0,u) 0 := by
    have ht : HasDerivAt (fun t : ℝ => t • u) u 0 := by simpa using (hasDerivAt_id' (0:ℝ)).smul_const u
    exact (hasDerivAt_const 0 x).prodMk ht
  have he : view p ∘ v=(fun t => (x,base p)+t • w) := by
    funext t
    ext <;> simp [view,v,lane,base,affine,w,Y,bias] <;> ring
  have hd : HasDerivAt (view p ∘ v) w 0 := by
    rw [he]
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add (x,base p)
  have h₀ : DifferentiableAt ℝ D (view p (x,0)) := by simpa [view]
  have ht : DifferentiableAt ℝ (view p) (x,0) := by
    have hl : Differentiable ℝ (lane p) := (lane_reg p).differentiable (by simp)
    unfold view
    fun_prop
  have h₁ := ((h₀.comp (x,0) ht).hasFDerivAt.comp_hasDerivAt_of_eq 0 hv (by simp [v]))
  exact h₁.unique (h.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp [view,v]))

theorem cols (h : DifferentiableAt ℝ D (x,base p)) :
    Da (D ∘ view p) x = col D (Y p) (x,base p) ∧
    Db (D ∘ view p) x = col D bias (x,base p) := by
  exact ⟨by simpa [Da] using col_view h (1,0),by simpa [Db] using col_view h (0,1)⟩

theorem ratio_view (h : AnalyticAt ℝ D (x,base p)) (hb : 0<Db (D ∘ view p) x)
    (ht : 0<deriv (ratio (D ∘ view p)) x) :
    0<Q D (x,base p) rad (Y p) * col D bias (x,base p) -
       col D (Y p) (x,base p) * Q D (x,base p) rad bias := by
  have hc : ContinuousAt (fun t => (t,base p)) x := by fun_prop
  have he : ratio (D ∘ view p) =ᶠ[𝓝 x]
      (fun t => col D (Y p) (t,base p) / col D bias (t,base p)) := by
    filter_upwards [hc.eventually h.eventually_analyticAt] with y hy
    obtain ⟨ha,hb⟩ := cols hy.differentiableAt
    exact congrArg₂ (· / ·) ha hb
  rw [he.deriv_eq] at ht
  rw [(cols h.differentiableAt).2] at hb
  have hd (v : Point) : HasDerivAt (fun t => col D v (t,base p)) (Q D (x,base p) rad v) x :=
    col_D h ((hasDerivAt_id x).prodMk (hasDerivAt_const x (base p))) rfl
  rw [((hd (Y p)).fun_div (hd bias) hb.ne').deriv] at ht
  exact (div_pos_iff_of_pos_right (sq_pos_of_pos hb)).mp ht

end Chambers.Ascend
