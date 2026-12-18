import CoveWalk261
import CoveChain261

/-! Lift both smooth saddle families through the
    affine wall into the mechanical chart. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Cove
open FourCycles
variable {v:Site} {m:Plane} {p:Params} {z:ℝ}
variable {b:Plane} {c:Link b} {g:Site→Plane} {j:ℝ}
abbrev Trip (g:Site→Plane) {b:Plane} (c:Link b) (j:ℝ):=Wire.Way (v:=map b) g c j
namespace Leg
def chartLine (b:Plane) (j:ℝ) (z:Plane):=(walk b z.1,j*z.2)
theorem chart_reg (h:Chart b) (j t:ℝ):AnalyticAt ℝ (chartLine b j) (0,t):=
  (h.1.regular_walk.comp (f:=Prod.fst) (x:=(0,t)) analyticAt_fst).prod (analyticAt_const.mul analyticAt_snd)
@[simp] theorem chart₀ (b:Plane) (j t:ℝ):chartLine b j (0,t)=(map b,j*t):=by simp [chartLine]
variable (L:Trip g c j)
def path:=L.g ∘ chartLine b j
theorem path_reg (h:Chart b) {t:ℝ} (ht:j*t<L.δ):AnalyticAt ℝ (path L) (0,t):=by
  have hs:AnalyticAt ℝ L.g (chartLine b j (0,t)):=by
    rw [chart₀];exact (L.solve.self_of_nhds _ ht).1
  exact hs.comp (chart_reg h j t)
theorem path_ode (h:Chart b) (hj:j^2=1) {t:ℝ} (ht:j*t<L.δ):
    ∀ᶠ w in 𝓝 ((0,t):Plane), HasDerivAt (fun s=>path L (w.1,s))
      ((plan (step b w.1)).field.eval (path L w)) w.2:=by
  have hh:Tendsto (chartLine b j) (𝓝 (0,t)) (𝓝 (map b,j*t)):=by
    simpa using (chart_reg h j t).continuousAt.tendsto
  filter_upwards [hh.fst_nhds.eventually L.solve,hh.snd_nhds.eventually_lt_const ht] with w hw ht
  have hd:HasDerivAt (fun s:ℝ=>j*s) j w.2:=by simpa using (hasDerivAt_id' w.2).const_mul j
  have he:HasDerivAt (fun s=>L.g (walk b w.1,s)) (vel (j • F (walk b w.1)) (path L w)) (j*w.2):=
    (hw _ ht).2
  have hu:=he.scomp w.2 hd
  rw [Wire.scaled,smul_smul,←pow_two,hj,one_smul] at hu
  exact hu

theorem same (hj:j^2=1) {t:ℝ} (ht:j*t≤0):path L (0,t)=c.z t:=by
  rw [path,comp_apply,chart₀,L.same _ ht]
  change c.z (j*(j*t))=c.z t
  rw [Wire.spin hj]
theorem derivative (h:Chart b) {t:ℝ} (ht:j*t<L.δ) : fderiv ℝ (path L) (0,t) (1,0)=fderiv ℝ L.g (map b,j*t) (tangent b,0):=by
  have hd:HasDerivAt (fun s:ℝ=>(s,t)) (1,0) 0:=(hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) t)
  have he:HasDerivAt (fun s:ℝ=>chartLine b j (s,t)) (tangent b,0) 0:=
    h.1.walk_deriv.prodMk (hasDerivAt_const (0:ℝ) (j*t))
  exact ((path_reg L h ht).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd rfl).unique
    ((L.solve.self_of_nhds _ ht).1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 he (chart₀ ..).symm)

def base (z:Plane):Plane×Plane:=(step b z.1,path L z)
def line:=transform ∘ base L
def speed:=boost ∘ base L
variable (h:Chart b) (hj:j^2=1) {t:ℝ} (ht:j*t≤0)
include h hj ht
omit h in
theorem begin:base L (0,t)=(b,c.z t):=by simp only [base,begin_step,same L hj ht]
omit hj in
theorem base_reg:AnalyticAt ℝ (base L) (0,t):=
  ((stepping b).comp (f:=Prod.fst) (x:=(0,t)) analyticAt_fst).prod (path_reg L h (ht.trans_lt L.pos))
theorem smooth:ContDiffAt ℝ 2 (line L) (0,t) ∧ ContDiffAt ℝ 2 (speed L) (0,t):=by
  have ha:=h.smooth (xsmall c h t)
  rw [←begin L hj ht] at ha
  exact ⟨ha.1.comp (0,t) (base_reg L h ht).contDiffAt,ha.2.comp (0,t) (base_reg L h ht).contDiffAt⟩
end Leg
end Chambers.Sct.Jump.Shoal.Cove
