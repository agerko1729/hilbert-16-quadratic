import BeaconFamily261
import JettyGauge261

/-! The parameterized stable and unstable
    manifolds give the families used by the
    ancillary endpoint variation calculation. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Wire.Fresh
open FourCycles
open BeaconForce (Column Family move)

variable {v:Site} {c:Knot v} {j:ℝ} {a:Site→Plane}
def vector (X:Column):Site:=((0,X.C),0,X.e,X.j)
def walk (v:Site) (X:Column) (s:ℝ):=v+s • vector X
@[simp] theorem begin_walk (v:Site) (X:Column):walk v X 0=v:=by simp [walk]
theorem walk_eq (v:Site) (X:Column) (s:ℝ):decode (walk v X s)=move (decode v) X s:=by
  simp [walk,vector,move,decode]
theorem walk_deriv (v:Site) (X:Column):HasDerivAt (walk v X) (vector X) 0:=by
  unfold walk;simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (vector X)).const_add v
def chartLine (v:Site) (X:Column) (j:ℝ) (z:Plane):=(walk v X z.1,j*z.2)
theorem chart_reg (v:Site) (X:Column) (j:ℝ):ContDiff ℝ ω (chartLine v X j):=by
  unfold chartLine walk;fun_prop
@[simp] theorem chart₀ (v:Site) (X:Column) (j t:ℝ):chartLine v X j (0,t)=(v,j*t):=by simp [chartLine]
theorem spin (hj:j^2=1) (x:ℝ):j*(j*x)=x:=by rw [←mul_assoc,←pow_two,hj,one_mul]
variable (L:Way a c j) (X:Column)
def path:=L.g ∘ chartLine v X j
theorem path_reg {t:ℝ} (ht:j*t<L.δ):AnalyticAt ℝ (path L X) (0,t):=by
  have hs:AnalyticAt ℝ L.g (chartLine v X j (0,t)):=by
    rw [chart₀];exact (L.solve.self_of_nhds _ ht).1
  exact hs.comp (chart_reg v X j).contDiffAt.analyticAt
theorem path_ode (hj:j^2=1) {t:ℝ} (ht:j*t<L.δ):
    ∀ᶠ w in 𝓝 ((0,t):Plane), HasDerivAt (fun s=>path L X (w.1,s))
      ((move (decode v) X w.1).field.eval (path L X w)) w.2:=by
  have hh:Tendsto (chartLine v X j) (𝓝 (0,t)) (𝓝 (v,j*t)):=by
    simpa using (chart_reg v X j).continuous.tendsto (0,t)
  filter_upwards [hh.fst_nhds.eventually L.solve,hh.snd_nhds.eventually_lt_const ht] with w hw ht
  have hd:HasDerivAt (fun s:ℝ=>j*s) j w.2:=by simpa using (hasDerivAt_id' w.2).const_mul j
  have he:HasDerivAt (fun s=>L.g (walk v X w.1,s)) (vel (j • F (walk v X w.1)) (path L X w)) (j*w.2):=
    (hw _ ht).2
  have hu:=he.scomp w.2 hd
  rw [scaled,walk_eq,smul_smul,←pow_two,hj,one_smul] at hu
  exact hu

def family (hj:j^2=1) {S:Set ℝ} (hs:∀ t∈S,j*t≤0):Family (decode v) c.z X S where
  f:=path L X
  same t ht:=by
    rw [path,comp_apply,chart₀,L.same _ (hs t ht),ride,spin hj]
  smooth t ht:=(path_reg L X ((hs t ht).trans_lt L.pos)).contDiffAt
  ode t ht:=path_ode L X hj ((hs t ht).trans_lt L.pos)
theorem dir {t:ℝ} (ht:j*t<L.δ) : fderiv ℝ (path L X) (0,t) (1,0)=fderiv ℝ L.g (v,j*t) (vector X,0):=by
  have hd:HasDerivAt (fun s:ℝ=>(s,t)) (1,0) 0:=(hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) t)
  have he:HasDerivAt (fun s:ℝ=>chartLine v X j (s,t)) (vector X,0) 0:=
    (walk_deriv v X).prodMk (hasDerivAt_const (0:ℝ) (j*t))
  exact ((path_reg L X ht).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd rfl).unique
    ((L.solve.self_of_nhds _ ht).1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 he (chart₀ ..).symm)
theorem bounded (hj:j^2=1) {S:Set ℝ} (hs:∀ t∈S,j*t≤0) {F:Filter ℝ}
    (ht:Tendsto (fun t=>j*t) F atBot):ChamberEndpointVariation.Bounded (family L X hj hs).column F:=by
  obtain ⟨d,hd⟩:=L.slope (vector X)
  have hk:Tendsto (family L X hj hs).column F (𝓝 d):=by
    refine (hd.comp ht).congr' ?_
    filter_upwards [ht.eventually (eventually_lt_atBot L.δ)] with t ht
    exact (dir L X ht).symm
  let C:=max |d.1| |d.2|+1
  refine ⟨C,?_⟩
  have h₁:|d.1|<C:=(le_max_left ..).trans_lt (lt_add_one _)
  have h₂:|d.2|<C:=(le_max_right ..).trans_lt (lt_add_one _)
  filter_upwards [hk.fst_nhds.abs.eventually_lt_const h₁,hk.snd_nhds.abs.eventually_lt_const h₂]
    with t h₁ h₂ using ⟨h₁.le,h₂.le⟩

theorem measure {v:Site} {c:Knot v} (p:Flex.Panel v c) (X:Column)
    (hi:MeasureTheory.Integrable (BeaconForce.clock (decode v) c.z 0 X))
    (he:ChamberEndpointVariation.Decay (decode v) c.z atTop ∧ ChamberEndpointVariation.Decay (decode v) c.z atBot):
    fderiv ℝ p.gap v (vector X)=BeaconForce.outer c X:=by
  rw [p.derivative]
  let s:=p.S
  have hj:(-1:ℝ)^2=1:=by norm_num
  have hk:(1:ℝ)^2=1:=by norm_num
  have hm:∀ t∈Ici (0:ℝ),(-1:ℝ)*t≤0:=by intro t ht;simpa using ht
  have hn:∀ t∈Iic (0:ℝ),(1:ℝ)*t≤0:=by intro t ht;simpa using ht
  have h₁:Tendsto (fun t:ℝ=>(-1:ℝ)*t) atTop atBot:=by simpa using tendsto_neg_atTop_atBot (G:=ℝ)
  have h₂:Tendsto (fun t:ℝ=>(1:ℝ)*t) atBot atBot:=by simp only [one_mul];exact tendsto_id
  let l:ℝ→ℝ:=fun t=>-s.left.time (walk v X t)
  let r:ℝ→ℝ:=fun t=>s.right.time (walk v X t)
  have hl:l 0=0:=by simp [l,s.left.base]
  have hr:r 0=0:=by simp [r,s.right.base]
  have hu:DifferentiableAt ℝ l 0:=(s.left.reg.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (walk_deriv v X) (begin_walk v X).symm).neg.differentiableAt
  have hv:DifferentiableAt ℝ r 0:=(s.right.reg.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (walk_deriv v X) (begin_walk v X).symm).differentiableAt
  have hh:=BeaconForce.outer_height (sub_pos.mpr c.positive) hi he (family s.left X hj hm) (family s.right X hk hn)
    (bounded s.left X hj hm h₁) (bounded s.right X hk hn h₂) hl hr hu hv
  have hg:HasDerivAt (s.gap ∘ walk v X) (BeaconForce.outer c X) 0:=by
    simpa only [l,r,Flex.Split.gap,Strand.Slice.height,BeaconForce.Family.height,family,path,comp_def,chartLine,neg_one_mul,neg_neg,one_mul] using hh
  exact (s.analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (walk_deriv v X) (begin_walk v X).symm).unique hg
end Chambers.Sct.Jump.Wire.Fresh