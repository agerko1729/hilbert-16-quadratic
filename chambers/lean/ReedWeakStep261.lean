import ReedSafe261
import StrandClimbSlope261

/-! On the weak surface, reverse the
    saddle-opening motion and lower the
    affine tilt. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Reed
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
open ChamberTimeIntegral (eDir)
open Fade.Route (direction walk_deriv begin_walk walk_eq measure)
def East:Site:=vector eDir
theorem east_deriv (v:Site):HasDerivAt (tilt v) East 0:=by
  have he:tilt v=fun t=>line East (v,t):=by ext <;>simp [line,tilt,East,vector,eDir]
  rw [he];exact linear ..
theorem test_tilt (v:Site) (y t:ℝ):(decode (tilt v t)).R y=(decode v).R y+y*t:=by
  unfold Params.R Params.xNull decode tilt;dsimp only;ring
theorem moves (h:Well (decode v)):0<fderiv ℝ marginA v East ∧ 0<fderiv ℝ valueS v East:=by
  let p:=decode v
  have ha:0<p.A:=h.mode.1
  have ht:0<p.θ:=h.bound.1.2.2.2
  have hb:0<p.β:=(mul_pos (add_pos one_pos ha) ht).trans_le h.bound.2.2.2
  have hg:marginA ∘ tilt v=fun t=>marginA v+p.A*t:=by
    ext t;exact test_tilt v p.A t
  have he:valueS ∘ tilt v=fun t=>p.θ/(p.β-t/(1+p.A))-p.f p.p:=by
    ext t
    have hu:(decode (tilt v t)).β=p.β-t/(1+p.A):=by
      rw [Params.β,test_tilt,Params.β];change (_ + -1*t)/(1+p.A)=_
      ring
    unfold comp valueS Fade.score;rw [hu];rfl
  have hd:= (smooth_margin h.mode).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (east_deriv v) (tilt₀ v).symm
  have hs:= (smooth_score h).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (east_deriv v) (tilt₀ v).symm
  rw [hg] at hd
  rw [he] at hs
  have hi:=hasDerivAt_id' (0:ℝ)
  have hu:=hd.unique ((hi.const_mul p.A).const_add (marginA v))
  have hn:p.β-0/(1+p.A)≠0:=by simpa using hb.ne'
  have hh:=hs.unique (((hasDerivAt_const _ p.θ).fun_div ((hi.div_const (1+p.A)).const_sub p.β) hn).sub_const (p.f p.p))
  simp only [zero_mul,zero_div,sub_zero,mul_one,zero_sub,mul_neg,neg_neg] at hu hh
  rw [hu,hh];exact ⟨ha,by positivity⟩

theorem still (h:Fade.Proper v) (t:ℝ):
    fderiv ℝ marginA v (direction v t)=0 ∧ fderiv ℝ valueS v (direction v t)=0:=by
  let W:=Fade.Route.walk h.1 t
  have hd:= (smooth_margin h.well.mode).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (walk_deriv h.1 t) (begin_walk h.1 t).symm
  have hs:= (smooth_score h.well).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (walk_deriv h.1 t) (begin_walk h.1 t).symm
  have hm:∀ᶠ s in 𝓝 (0:ℝ),marginA (W s)=0 ∧ valueS (W s)=0:=by
    filter_upwards [ChamberWeakPath.retains h.1 t] with s hh
    change ChamberWeakWall.Wall (decode (W s)) at hh
    refine ⟨hh.root,?_⟩
    unfold valueS Fade.score;rw [hh.cubic,mul_div_cancel_left₀ _ hh.bp.ne',sub_self]
  exact ⟨hd.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq (hm.mono fun _ h=>h.1)),
    hs.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq (hm.mono fun _ h=>h.2))⟩

theorem weak_dir (h:Fade.Proper v):∃ d:Site,fderiv ℝ marginA v d<0 ∧ fderiv ℝ valueS v d<0 ∧ Clears v d:=by
  obtain ⟨hm,hs⟩:=moves h.well
  by_cases hi:circuit (F v)
  swap
  · exact ⟨-East,by rwa [map_neg,neg_neg_iff_pos],by rwa [map_neg,neg_neg_iff_pos],.inl hi⟩
  obtain ⟨a,k⟩:=h.peak
  have ha:2<(decode v).A:=(Fade.above h.2.1 h.1.hi).trans h.domain.2.2.2.1
  obtain ⟨c,p,hp⟩:=panel k ha.le hi
  obtain ⟨x,_,hx,_⟩:=ChamberWeakPath.variation h.1 c
  have he:=p.analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (walk_deriv h.1 x) (begin_walk h.1 x).symm
  have hv:=he.unique (measure h.1 x p)
  let D(t:ℝ):= -direction v x - t • East
  have hc:Continuous (fun t=>fderiv ℝ p.gap v (D t)):=by unfold D;fun_prop
  have hd:0<fderiv ℝ p.gap v (D 0):=by simpa [D,hv] using neg_pos.mpr hx
  obtain ⟨t,ht,hh⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),0<t from eventually_mem_nhdsWithin).and
    ((hc.continuousAt.eventually_const_lt hd).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨D t,?_,?_,.inr ⟨c,p,hp,hh⟩⟩
  · simpa [D,map_sub,map_neg,map_smul,(still h x).1] using mul_pos ht hm
  simpa [D,map_sub,map_neg,map_smul,(still h x).2] using mul_pos ht hs

end Chambers.Sct.Jump.Reed
