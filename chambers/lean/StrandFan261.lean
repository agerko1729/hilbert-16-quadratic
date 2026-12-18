import StrandRib261

/-! The incoming and outgoing graphs enclose
    a nondegenerate sector below the saddle. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Strand
open Chambers.Affine
def flip (v:Site):Site:=(-v.1,v.2)
theorem flip_smooth:ContDiff ℝ ω flip:=by unfold flip;fun_prop
theorem flip_matrix(v:Site):mat (flip v)= -mat v:=by
  ext <;>simp [flip,mat,jac]<;>ring
theorem reverse_good{v:Site}(h:Good (mat v)):Good (mat (flip v)):=by
  constructor
  · have hm:=h.1
    unfold mat at hm
    change determinant (jac (-v.1) v.2)<0
    rw [determinant_jac,Node.neg_det,←determinant_jac];exact hm
  rw [flip_matrix];exact neg_ne_zero.mpr h.2
theorem loss_reverse(v:Site):loss v-loss (flip v)=tr v.1 v.2:=by
  unfold loss rateN disc mat flip
  simp only [trace_jac,determinant_jac,Node.neg_tr,Node.neg_det,neg_sq]
  ring
structure Fan (u:Site) where
  positive:0<(mat u).1.2
  expands:0<tr u.1 u.2
  out:Thread u
  inc:Thread (flip u)
  r:out.Chart
  l:inc.Chart
variable {u v:Site}
theorem fan (hp:0<(mat u).1.2) (hd:det u.1 u.2<0) (ht:0<tr u.1 u.2):Nonempty (Fan u):=by
  have hg:Good (mat u):=⟨by rwa [mat,determinant_jac],hp.ne'⟩
  obtain ⟨r⟩:=thread hg
  obtain ⟨l⟩:=thread (reverse_good hg)
  exact ⟨⟨hp,ht,r,l,r.chart.some,l.chart.some⟩⟩
namespace Fan
variable (b:Fan u)
def left (w:Trace):=b.r.rib w
def right (w:Trace):=b.l.rib (flip w.1,w.2)
theorem analytic:AnalyticAt ℝ b.left (u,u.2.2) ∧ AnalyticAt ℝ b.right (u,u.2.2):=by
  have h:AnalyticAt ℝ (fun w:Trace=>(flip w.1,w.2)) (u,u.2.2):=
    (flip_smooth.contDiffAt.analyticAt.comp analyticAt_fst).prod analyticAt_snd
  exact ⟨b.r.smooth_rib,b.l.smooth_rib.comp (f:=fun w:Trace=>(flip w.1,w.2)) (x:=(u,u.2.2)) h⟩
theorem center:∀ᶠ v in 𝓝 u,b.left (v,v.2.2)=v.2.1 ∧ b.right (v,v.2.2)=v.2.1:=
  b.r.anchored.and (flip_smooth.continuous.continuousAt.eventually b.l.anchored)
include b in
theorem slope:(A (flip u)).1.1<(A u).1.1:=by
  have hm: (mat (flip u)).1.2= -(mat u).1.2:=by rw [flip_matrix];rfl
  have hn: (mat (flip u)).2.2= -(mat u).2.2:=by rw [flip_matrix];rfl
  change (rateP (mat (flip u))-(mat (flip u)).2.2)/(mat (flip u)).1.2 <
    (rateP (mat u)-(mat u).2.2)/(mat u).1.2
  rw [hm,hn,div_neg,←neg_div,div_lt_div_iff_of_pos_right b.positive]
  linarith only [b.out.good.above,b.inc.good.above]
theorem width:∀ᶠ w in 𝓝 (u,u.2.2),w.2<w.1.2.2 → b.left w<b.right w:=by
  let H(w:Trace):=(w.1,w.1.2.2-w.2)
  have h:ContDiff ℝ ω H:=by unfold H;fun_prop
  let D(w:Trace):=b.right (H w)-b.left (H w)
  have ha:AnalyticAt ℝ D (u,0):=by
    have hh:AnalyticAt ℝ (b.right-b.left) (H (u,0)):=by
      simp only [H,sub_zero];exact b.analytic.2.sub b.analytic.1
    exact hh.comp h.contDiffAt.analyticAt
  have hd:HasDerivAt (fun t=>D (u,t)) (-(A (flip u)).1.1-(-(A u).1.1)) 0:=
    b.l.rib_rate.fun_sub b.r.rib_rate
  have he:=Sct.Jump.gains ha (by rw [hd.deriv];linarith only [b.slope])
  have ht:Tendsto H (𝓝 (u,u.2.2)) (𝓝 (u,0)):=by simpa [H] using h.continuous.tendsto (u,u.2.2)
  filter_upwards [ht.eventually he,continuousAt_fst.eventually b.center] with w he hv hw
  have hh:=he (sub_pos.mpr hw)
  simp only [D,H,sub_sub_cancel,sub_zero,Prod.mk.eta,hv.1,hv.2,sub_self] at hh
  exact sub_pos.mp hh
end Fan
end Chambers.Strand