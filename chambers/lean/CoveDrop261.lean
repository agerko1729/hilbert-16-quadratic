import ShoalApex261

/-! Lowering C at fixed q and A splits the two
    opposite zeros on the weak sheet. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Cove
open FourCycles
variable {v:Site} {m:Plane} {p:Params} {z:ℝ}
open Fade (tower axis is_tower Domain)
variable {f:Coeff} {b:Plane} {P:ℝ→Plane} {x y:ℝ}

def drop (b:Plane) (s:ℝ):Space:=axis (map b) - ((0,s),0)
def factorC (b:Plane):=(1-Q b)*(1+A b)^2/(1-Q b-Q b*A b)
def normal (b:Plane) (y:ℝ):=(y-A b)*(1+y-factorC b)

@[simp] theorem drop_zero (b:Plane):drop b 0=axis (map b):=sub_zero _
theorem Chart.proper (h:Chart b):Shoal.Proper (map b):=⟨h.wall,h.1.qp⟩
theorem Chart.restore (h:Chart b):tower (drop b 0)=map b:=by rw [drop_zero,is_tower h.proper.1]
theorem drop_at (b:Plane) (x:ℝ):drop b x=((Q b,C b-x),A b):=by
  change ((Q b-0,C b-x),A b-0)=_
  simp
theorem balanceC (h:Chart b) (x y:ℝ):
    (decode (tower (drop b x))).R y=(plan b).R y-x*normal b y:=by
  have he:plan b=decode (tower (drop b 0)):=by rw [h.restore];rfl
  rw [he,drop_at,drop_at,sub_zero]
  unfold Params.R Params.xNull decode tower Fade.paint Fade.cap Fade.ink Fade.canvas
    ChamberWeakPath.ew ChamberWeakPath.jh Params.γ Params.k Params.t normal factorC
  dsimp only;ring
theorem Chart.factorC (h:Chart b):1<factorC b:=by
  have hk:0<1-Q b:=by linarith only [h.narrow]
  have hd:0<1-Q b-Q b*A b:=h.proper.domain.top
  have hh:0<(1-Q b)*((1+A b)^2-1):=mul_pos hk (by nlinarith only [h.pos,sq_nonneg (A b)])
  rw [Cove.factorC,lt_div_iff₀ hd]
  linarith only [hh,mul_pos h.1.qp h.pos]
theorem Chart.normal (h:Chart b) (hy:y<0):0<normal b y:=
  mul_pos_of_neg_of_neg (sub_neg.mpr (hy.trans h.pos)) (by linarith only [hy,h.factorC])
theorem Chart.wet (h:Chart b) (hx:0<x):Wet (tower (drop b x)):=by
  have hn:=neg_neg_of_pos h.1.width
  refine ⟨-n b,hn,?_⟩
  rw [balanceC h,h.seam.left.2]
  exact sub_neg.mpr (mul_pos hx (h.normal hn))
theorem Chart.drop (h:Chart b):AnalyticAt ℝ (uncurry drop) (b,x):=by
  have hk:AnalyticAt ℝ (fun w:Plane×ℝ=>map w.1) (b,x):=h.1.plan_smooth.comp (f:=Prod.fst) (x:=(b,x)) analyticAt_fst
  have hi:AnalyticAt ℝ (fun w:Plane×ℝ=>axis (map w.1)) (b,x):=(analyticAt_fst.comp hk).prod (analyticAt_fst.comp (analyticAt_snd.comp hk))
  exact hi.sub ((analyticAt_const.prod analyticAt_snd).prod analyticAt_const)
theorem Chart.weight_smooth (h:Chart b) (y:ℝ):DifferentiableAt ℝ (fun w=>Cove.normal w y) b:=by
  have hm:=h.1.plan_smooth.differentiableAt
  have ha:DifferentiableAt ℝ A b:=hm.snd.fst
  have hq:DifferentiableAt ℝ Q b:=hm.fst.fst
  have hd:0<1-Q b-Q b*A b:=h.proper.domain.top
  unfold Cove.normal Cove.factorC;fun_prop (disch:=positivity)
theorem Chart.R_smooth (h:Chart b) (hy:y<0):DifferentiableAt ℝ (fun w=>(plan w).R y) b:=by
  have hq:0<(map b).1.1:=h.1.qp
  have hn:=hy.ne
  have hg:DifferentiableAt ℝ (fun w:Site=>(decode w).R y) (map b):=by
    unfold Params.R Params.xNull decode;fun_prop (disch:=positivity)
  exact hg.comp b h.1.plan_smooth.differentiableAt

end Chambers.Sct.Jump.Shoal.Cove
