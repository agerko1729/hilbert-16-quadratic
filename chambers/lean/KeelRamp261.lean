import KeelWeak261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Keel
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}

open Fade.Route (direction walk_deriv begin_walk)
def slide (v:Site) (x t:ℝ):= -direction v x - t • east v
theorem downward (h:Proper v) (hx:0≤x):∀ᶠ t in 𝓝 (0:ℝ),Frees v (slide v x t):=by
  suffices hh:∀ᶠ t in 𝓝 (0:ℝ),Falling v (line (slide v x t)) from
    hh.mono (fun t ht=>descends (line_move v _) ht h.well)
  by_cases hw:Wet v
  · exact .of_forall fun _ h=>(h hw).elim
  have hm:=h.well.well hw
  by_cases hz:∃y,Wall (decode v) y
  swap;exact .of_forall (fun _ _ y hy he=>(hz ⟨-y,neg_pos.mpr hy,by rwa [neg_neg]⟩).elim)
  obtain ⟨y,hy⟩:=hz
  obtain ⟨s,hs,hd⟩:=ChamberWeakPath.opens h.1 hx h.2 y hy.1 hy.2 (hy.at_min hm) (fun _=> -y) (by fun_prop) rfl
  let H(w:Site):=(decode w).R (-y)
  have hc:AnalyticAt ℝ H v:=by
    have hq:=h.2
    have hh:=neg_ne_zero.mpr hy.1.ne'
    unfold H Params.R Params.xNull decode
    apply ContDiffAt.analyticAt;fun_prop (disch:=positivity)
  have hi:=hc.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (walk_deriv h.1 x) (begin_walk h.1 x).symm
  have he:fderiv ℝ H v (direction v x)=s:=hi.unique hd
  have hb:fderiv ℝ H v (slide v x 0)<0:=by simpa [slide,he] using neg_neg_of_pos hs
  have hu:Continuous (fun t=>fderiv ℝ H v (slide v x t)):=by unfold slide;fun_prop
  filter_upwards [hu.continuousAt.eventually_lt_const hb] with t ht _ z hz he
  have hr:Wall (decode v) (-z):=⟨neg_pos.mpr hz,by rwa [neg_neg]⟩
  have hv:z= -y:=by linarith only [hy.unique hm hr]
  rw [hv]
  exact (speed hc).trans_lt ht
theorem positive_way (h:Proper v):∃ x:ℝ,0≤x ∧ ∀ᶠ t in 𝓝 (0:ℝ),Clears v (slide v x t):=by
  by_cases hi:circuit (F v)
  swap;exact ⟨0,le_rfl,.of_forall fun _=>.inl hi⟩
  obtain ⟨a,k⟩:=h.peak
  have ha:2<(decode v).A:=(Fade.above h.2 h.1.hi).trans h.domain.2.2.2.1
  obtain ⟨c,p,hp⟩:=panel k ha.le hi
  obtain ⟨x,hx,hd,_⟩:=ChamberWeakPath.variation h.1 c
  have he:=p.analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (walk_deriv h.1 x) (begin_walk h.1 x).symm
  have hv:=he.unique (Route.measure h.1 x p)
  have hc:Continuous (fun t=>fderiv ℝ p.gap v (slide v x t)):=by unfold slide;fun_prop
  have hh:0<fderiv ℝ p.gap v (slide v x 0):=by simpa [slide,hv] using neg_pos.mpr hd
  exact ⟨x,hx.1.le,(hc.continuousAt.eventually_const_lt hh).mono (fun _ ht=>.inr ⟨c,p,hp,ht⟩)⟩
theorem weak_dir (h:Proper v):∃ d:Site,fderiv ℝ marginA v d<0 ∧ fderiv ℝ limitScore v d<0 ∧ Clears v d ∧ Frees v d:=by
  obtain ⟨hm,hs⟩:=moves h
  obtain ⟨x,hx,hh⟩:=positive_way h
  obtain ⟨t,ht,hi,hg⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),0<t from eventually_mem_nhdsWithin).and
    ((hh.and (downward h hx)).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨slide v x t,?_,?_,hi,hg⟩
  · simpa [slide,map_sub,map_neg,map_smul,(fixed_score h x).1] using mul_pos ht hm
  simpa [slide,map_sub,map_neg,map_smul,(fixed_score h x).2] using mul_pos ht hs
end Chambers.Sct.Jump.Shoal.Keel
