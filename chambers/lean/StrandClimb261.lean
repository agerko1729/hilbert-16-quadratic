import StrandTiny261
import StrandRefWeakPath261

/-! Both analytic saddle arcs along the
    moving order-two weak focus sheet. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Fade
open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
namespace Route
open ChamberWeakPath (Family curve)
open ChamberWeakWall (Wall)
open Wire (Way ride spin scaled back Panel Split)
variable {c:Knot v} {j:ℝ}
def walk (_k:Wall (decode v)) (X s:ℝ):=recode (ChamberWeakPath.curve (decode v) X s)
def direction (v:Site) (X:ℝ):Site:=((0,X),1,ChamberWeakPath.E (decode v) X,ChamberWeakPath.J (decode v) X)
@[simp] theorem begin_walk (k:Wall (decode v)) (X:ℝ):walk k X 0=v:=by
  rw [walk,ChamberWeakPath.at_zero k];rfl
theorem walk_eq (k:Wall (decode v)) (X t:ℝ):decode (walk k X t)=ChamberWeakPath.curve (decode v) X t:=rfl
theorem walk_deriv (k:Wall (decode v)) (X:ℝ):HasDerivAt (walk k X) (direction v X) 0:=by
  obtain ⟨ha,hc,he,hj⟩:=ChamberWeakPath.moving k X
  exact ((hasDerivAt_const (0:ℝ) (decode v).q).prodMk hc).prodMk (ha.prodMk (he.prodMk hj))
theorem smooth (k:Wall (decode v)) (X:ℝ):AnalyticAt ℝ (walk k X) 0:=by
  have he:(decode v).k-(decode v).q*((decode v).A+0)≠0:=by simpa using (ChamberWeakPath.pos k).ne'
  unfold walk ChamberWeakPath.curve ChamberWeakPath.ew ChamberWeakPath.jh recode
  dsimp only
  apply ContDiffAt.analyticAt;fun_prop (disch:=assumption)
def chartLine (k:Wall (decode v)) (X:ℝ) (j:ℝ) (z:Plane):=(walk k X z.1,j*z.2)
theorem chart_reg (k:Wall (decode v)) (X:ℝ) (j t:ℝ):AnalyticAt ℝ (chartLine k X j) (0,t):=
  ((smooth k X).comp (f:=Prod.fst) (x:=(0,t)) analyticAt_fst).prod (analyticAt_const.mul analyticAt_snd)
@[simp] theorem chart₀ (k:Wall (decode v)) (X:ℝ) (j t:ℝ):chartLine k X j (0,t)=(v,j*t):=by simp [chartLine]
variable (k:Wall (decode v)) (L:Way a c j) (X:ℝ)
def path:=L.g ∘ chartLine k X j
theorem path_reg {t:ℝ} (ht:j*t<L.δ):AnalyticAt ℝ (path k L X) (0,t):=by
  have hs:AnalyticAt ℝ L.g (chartLine k X j (0,t)):=by
    rw [chart₀];exact (L.solve.self_of_nhds _ ht).1
  exact hs.comp (chart_reg k X j t)
theorem path_ode (hj:j^2=1) {t:ℝ} (ht:j*t<L.δ):
    ∀ᶠ w in 𝓝 ((0,t):Plane), HasDerivAt (fun s=>path k L X (w.1,s))
      ((ChamberWeakPath.curve (decode v) X w.1).field.eval (path k L X w)) w.2:=by
  have hh:Tendsto (chartLine k X j) (𝓝 (0,t)) (𝓝 (v,j*t)):=by
    simpa using (chart_reg k X j t).continuousAt.tendsto
  filter_upwards [hh.fst_nhds.eventually L.solve,hh.snd_nhds.eventually_lt_const ht] with w hw ht
  have hd:HasDerivAt (fun s:ℝ=>j*s) j w.2:=by simpa using (hasDerivAt_id' w.2).const_mul j
  have he:HasDerivAt (fun s=>L.g (walk k X w.1,s)) (vel (j • F (walk k X w.1)) (path k L X w)) (j*w.2):=
    (hw _ ht).2
  have hu:=he.scomp w.2 hd
  rw [scaled,walk_eq,smul_smul,←pow_two,hj,one_smul] at hu
  exact hu

def family (hj:j^2=1) {S:Set ℝ} (hs:∀ t∈S,j*t≤0):Family (decode v) c.z X S where
  f:=path k L X
  same t ht:=by
    rw [path,comp_apply,chart₀,L.same _ (hs t ht),ride,spin hj]
  smooth t ht:=(path_reg k L X ((hs t ht).trans_lt L.pos)).contDiffAt
  ode t ht:=path_ode k L X hj ((hs t ht).trans_lt L.pos)
theorem dir {t:ℝ} (ht:j*t<L.δ) : fderiv ℝ (path k L X) (0,t) (1,0)=fderiv ℝ L.g (v,j*t) (direction v X,0):=by
  have hd:HasDerivAt (fun s:ℝ=>(s,t)) (1,0) 0:=(hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) t)
  have he:HasDerivAt (fun s:ℝ=>chartLine k X j (s,t)) (direction v X,0) 0:=
    (walk_deriv k X).prodMk (hasDerivAt_const (0:ℝ) (j*t))
  exact ((path_reg k L X ht).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd rfl).unique
    ((L.solve.self_of_nhds _ ht).1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 he (chart₀ ..).symm)
theorem bounded (hj:j^2=1) {S:Set ℝ} (hs:∀ t∈S,j*t≤0) {F:Filter ℝ}
    (ht:Tendsto (fun t=>j*t) F atBot):ChamberEndpointVariation.Bounded (family k L X hj hs).column F:=by
  obtain ⟨d,hd⟩:=L.slope (direction v X)
  have hk:Tendsto (family k L X hj hs).column F (𝓝 d):=by
    refine (hd.comp ht).congr' ?_
    filter_upwards [ht.eventually (eventually_lt_atBot L.δ)] with t ht
    exact (dir k L X ht).symm
  let C:=max |d.1| |d.2|+1
  refine ⟨C,?_⟩
  have h₁:|d.1|<C:=(le_max_left ..).trans_lt (lt_add_one _)
  have h₂:|d.2|<C:=(le_max_right ..).trans_lt (lt_add_one _)
  filter_upwards [hk.fst_nhds.abs.eventually_lt_const h₁,hk.snd_nhds.abs.eventually_lt_const h₂]
    with t h₁ h₂ using ⟨h₁.le,h₂.le⟩
end Route
end Chambers.Sct.Jump.Fade