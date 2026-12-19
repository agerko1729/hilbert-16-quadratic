import PorticoHeath261
import DuplexLane261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Local
open Hinge.Pier (Yard)
open FourCycles.Confinement (HasRay ZeroTrace Signed)
open RootsChart
open FourCycles.Confinement.Hopf (Half)
open FourCycles.Focus.General (D4 D6 D8 mode)
variable {H:Signed (field f) 0} {B:Half H} {r s:ℝ} {u:Data}
abbrev Leaf:=Coeff×ℝ
def mark (f:Coeff):Hopf.Mark:=(f,0)
def front (H:Signed (field f) 0) (v:Leaf):=Signed.gap H (Hopf.data (mark v.1),v.2)
def shift (v:Leaf):=Hopf.drift v.1 0 v.2
def feather (v:Leaf×ℝ):Leaf:=(shift (v.1.1,v.2),v.1.2)
lemma smooth:ContDiff ℝ ω (fun v:Leaf=>(Hopf.data (mark v.1),v.2)):=
  (Hopf.data_smooth.comp (contDiff_fst.prodMk contDiff_const)).prodMk contDiff_snd
lemma an_front (H:Signed (field f) 0):AnalyticAt ℝ (front H) (f,0):=
  (Signed.gap_analytic H).comp_of_eq smooth.contDiffAt.analyticAt rfl
lemma physical (H:Signed (field f) 0) (h:ZeroTrace (field f) 0):
    ∀ᶠv in 𝓝 ((f,0):Leaf),vel v.1 0=0→0<v.2→HasRay (field v.1) 0 v.2 ∧ gap v.1 v.2=v.2*front H v:=by
  filter_upwards [(smooth.continuous.tendsto (f,0)).eventually (Signed.physical H),
    (smooth.continuous.tendsto (f,0)).eventually (FourCycles.Confinement.Hopf.hasRay H h)] with v hv hw he hp
  simp only [Hopf.data,mark,FourCycles.Flow.field_coefficients] at hv hw
  have hi:=(field_eval ..).trans he
  exact ⟨hw hi hp,hv hp hi⟩
lemma flat_front (H:Signed (field f) 0) (h:ZeroTrace (field f) 0):
    ∀ᶠg in 𝓝 f,vel g 0=0→(front H (g,0)<0 ↔ tr g 0<0) ∧ (front H (g,0)=0 ↔ tr g 0=0):=by
  have ha:Continuous mark:=by unfold mark;fun_prop
  filter_upwards [(ha.tendsto _).eventually (Hopf.gap_zero H h)] with g hg he
  obtain ⟨ht,hh⟩:=hg he
  change front H (g,0)=_ at hh
  rw [hh,sub_neg,sub_eq_zero,Real.exp_lt_one_iff,Real.exp_eq_one_iff]
  change (tr g 0/2*_ <0↔_) ∧ (tr g 0/2*_=0↔_)
  constructor
  · exact ⟨fun h=>by linarith only [neg_of_mul_neg_left h ht.le],fun h=>mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos h (by norm_num)) ht⟩
  simp only [mul_eq_zero,ht.ne',or_false,div_eq_zero_iff,OfNat.ofNat_ne_zero]
lemma smooth_shift:ContDiff ℝ ω shift:=by
  apply contDiff_pi.mpr;intro i;fin_cases i <;>simp [shift,Hopf.drift] <;>fun_prop
lemma smooth_feather:ContDiff ℝ ω feather:=(smooth_shift.comp (contDiff_fst.fst.prodMk contDiff_snd)).prodMk contDiff_fst.snd
@[simp] lemma feather_start (v:Leaf):feather (v,0)=v:=by unfold feather shift;rw [Hopf.drift_start]
lemma shift_rate (H:Signed (field f) 0) (h:ZeroTrace (field f) 0) (he:vel f 0=0):
    HasDerivAt (fun t=>front H (feather ((f,0),t))) (FourCycles.Confinement.turnTime (field f) 0) 0:=by
  let q:=fun t=>mark (Hopf.drift f 0 t)
  have hq:ContDiff ℝ ω q:=(Hopf.drift_smooth f 0).prodMk contDiff_const
  have hx:q 0=(f,0):=by simp [q,mark,Hopf.drift_start]
  have ht:Tendsto q (𝓝 0) (𝓝 (f,0)):=hx ▸ hq.continuous.tendsto 0
  let T:=fun t=>Signed.timeOf H (Hopf.rad (q t))
  have hT:T 0=FourCycles.Confinement.turnTime (field f) 0:=by change Signed.timeOf H (Hopf.rad (q 0))=_;rw [hx];exact Signed.time_base _
  have hd:DifferentiableAt ℝ T 0:=by
    have hb:AnalyticAt ℝ (fun w=>Hopf.rad (q w)) 0:=((Hopf.data_smooth.comp hq).prodMk contDiff_const).contDiffAt.analyticAt
    exact ((Signed.time_analytic H).comp_of_eq hb (by rw [hx];rfl)).differentiableAt
  have hv:(fun t=>front H (feather ((f,0),t)))=ᶠ[𝓝 0] fun t=>Real.exp (t*T t)-1:=by
    filter_upwards [ht.eventually (Hopf.gap_zero H h)] with t hv
    have hz:vel (q t).1 (q t).2=0:=(Hopf.drift_zero _ _ _).trans he
    change Signed.gap H (Hopf.rad (q t))=_
    rw [(hv hz).2,show tr (q t).1 (q t).2/2=t by
      dsimp [q,mark];rw [Hopf.drift_tr,←field_trace,h.trace];ring]
  have hD:HasDerivAt (fun t=>Real.exp (t*T t)-1) (FourCycles.Confinement.turnTime (field f) 0) 0:=by
    simpa [hT] using (((hasDerivAt_id' (0:ℝ)).fun_mul hd.hasDerivAt).exp.sub_const 1)
  exact hD.congr_of_eventuallyEq hv
lemma sheet (H:Signed (field f) 0) (h:ZeroTrace (field f) 0) (he:vel f 0=0):
    ∃L:Leaf→ℝ,L (f,0)=0 ∧ AnalyticAt ℝ L (f,0) ∧ (∀ᶠv in 𝓝 (f,0),front H (feather (v,L v))=0) ∧
      (∀ᶠv in 𝓝 (f,0),front H v=0→L v=0):=by
  have hv:AnalyticAt ℝ (front H ∘ feather) ((f,0),0):=(an_front H).comp_of_eq smooth_feather.contDiffAt.analyticAt (feather_start _)
  have hz:front H (f,0)=0:=((flat_front H h).self_of_nhds he).2.mpr ((field_trace ..).symm.trans h.trace)
  obtain ⟨L,ho,hc,hl,hh⟩:=Fence.Two.implicit hv (by simp [hz]) ((shift_rate H h he).deriv.trans_ne h.Tpos.ne')
  refine ⟨L,ho,hc,hl,?_⟩
  have hi:Continuous (fun v:Leaf=>(v,(0:ℝ))):=by fun_prop
  filter_upwards [(hi.tendsto (f,0)).eventually hh] with v hh hv
  exact hh.mp (by simp [hv])
end Local
end Chambers.Portico
