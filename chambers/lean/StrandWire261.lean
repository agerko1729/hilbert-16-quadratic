import StrandRefSingleLoop261
import StrandSlice261
import StrandCrest261

/-! Both incoming and outgoing branches are
    actual trajectories at a three-direction
    saddle homoclinic. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump
open FourCycles Confinement

variable {u v:Site} {m:Plane} {f:Coeff}
abbrev Knot (v:Site):=ChamberRight.Homoclinic (decode v)
theorem Crest.curve (h:Crest v m) (hw:Well (decode v)) (hh:Curl v m):
    Nonempty (ChamberHomoclinic.Path (decode v) m.2):=by
  obtain ⟨z,hz,hm,h₁,h₂⟩:=hh
  exact ⟨⟨h.above hw,h.root hw,z,hz,hm,by rwa [←h.form hw],by rwa [←h.form hw]⟩⟩
theorem Bed.general (h:Bed f u) (hv:v∈shell f u):ChamberLoopMass.General (decode v):=by
  have hg:=h.well hv
  have hA:2≤(decode v).A:=(h.skeleton hv).2.2
  have ht:=h.excess hv
  exact ⟨hg.bound.1.1,hg.bound.1.2.1,hg.bound.2.1,hg.mode.2.1,hg.bound.2.2.1,
    (mul_le_mul_of_nonneg_right (by linarith) hg.bound.1.2.2.2.le).trans_lt ht,ht⟩
theorem Bed.knot (h:Bed f u) (hv:v∈shell f u) (he:circuit (F v)) :
    ∃ m,Crest v m ∧ ∃ c:Knot v,(decode v).A+c.h=m.2 ∧ ChamberSingleLoop.Result c:=by
  have hw:=h.well hv
  obtain ⟨m,hm,hh⟩:=hw.curl he
  obtain ⟨z⟩:=hm.curve hw hh
  obtain ⟨c,_,hc,_,hk,_⟩:=ChamberSingleLoop.general (h.general hv) z
  exact ⟨m,hm,c,hc,hk⟩

namespace Wire
variable {a:Site→Plane} {c:Knot v} {j:ℝ}
def chart (a:Site→Plane) (j:ℝ) (w:Site):Strand.Site:=(j • F w,a w)
def ride (c:Knot v) (j t:ℝ):=c.z (j*t)
theorem scaled (j:ℝ) (w:Site) (z:Plane) : vel (j • F w) z=j • (decode w).field.eval z:=by
  rw [vel,smul_hom,Ascend.evalu];rfl
structure Data (v:Site) (a:Site→Plane) (c:Knot v):Prop where
  well:Well (decode v)
  smooth:AnalyticAt ℝ a v
  solve:∀ᶠ w in 𝓝 v,Crest w (a w)
  high:(decode v).A+c.h=(a v).2

theorem data (h:Crest v m) (hw:Well (decode v)) (hc:(decode v).A+c.h=m.2) : ∃ a,Data v a c:=by
  obtain ⟨a,ha,he,hs⟩:=h.branch hw
  exact ⟨a,hw,ha,hs,by rwa [he]⟩
variable (h:Data v a c)
include h
theorem Data.good (hj:j^2=1):Strand.Good (Strand.mat (chart a j v)):=by
  have hx:=h.solve.self_of_nhds
  have hy:0<(a v).2:=hx.pos h.well
  have hn:j≠0:=by intro e;norm_num [e] at hj
  constructor
  · change Affine.determinant (Affine.jac (j • F v) (a v))<0
    rw [Affine.determinant_jac,smul_det,hj,one_mul]
    exact hx.neg
  simpa [Strand.mat,chart,Affine.jac,F,Bautin.model] using mul_ne_zero hn hy.ne'
theorem Data.terminal (hj:j^2=1):Tendsto (ride c j) atBot (𝓝 (a v)):=by
  have hd: (-j)^2=1:=by rwa [neg_sq]
  have hk:((decode v).xNull ((decode v).A+c.h),(decode v).A+c.h)=a v:=by
    rw [h.high];exact (h.solve.self_of_nhds.form h.well).symm
  unfold ride
  simpa only [comp_def,neg_mul_neg,hk] using (c.stop (-j) hd).comp tendsto_neg_atBot_atTop
abbrev Way (a:Site→Plane) (c:Knot v) (j:ℝ):=Strand.Slice (chart a j) v (ride c j)
theorem Data.way (hj:j^2=1):Nonempty (Way a c j):=by
  have hu:Strand.ToSaddle (chart a j) v (ride c j):=by
    have ha:=model_analytic (v:=v) h.well.mode.2.2.1
    have h₀: AnalyticAt ℝ (fun _ : Site=>j) v:=analyticAt_const
    refine ⟨(h₀.smul ha).prod h.smooth,?_,h.good hj,?_,h.terminal hj⟩
    · filter_upwards [h.solve] with w hw
      change vel (j • F w) (a w)=0
      rw [scaled,show (decode w).field.eval (a w)=0 from (Ascend.evalu ..).trans hw.eval,smul_zero]
    intro t
    have hd:HasDerivAt (fun t:ℝ=>j*t) j t:=by simpa using (hasDerivAt_id' t).const_mul j
    change HasDerivAt _ (vel (j • F v) (c.z (j*t))) t
    rw [scaled]
    exact (c.ode (j*t)).scomp t hd
  apply hu.slice
  have hn:j≠0:=by intro e;norm_num [e] at hj
  have hz:0<(decode v).A-c.M:=sub_pos.mpr c.positive
  change (vel (j • F v) (c.z (j*0))).1≠0
  rw [mul_zero,scaled,c.turn,Params.field_nullcline _ hz.ne']
  exact mul_ne_zero hn (ChamberLoopGeometry.bottom c).ne'
end Wire
end Chambers.Sct.Jump
