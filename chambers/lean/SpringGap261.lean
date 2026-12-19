import SpringReserve261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Spring
open Offset (Raw)
open FourCycles Confinement One.Stable Ascend
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
open Surge.Fold (Book point)
open Surge.Fold.Book (W V)
open Ascend.Basin.Shove (Key)
variable {f:Coeff} {p:Raw} {m:Plane} {G:Set Plane} {x y s t M N:ℝ} {v:Key}
def k (p:Raw) (N:ℝ) (a:Coeff→Plane) (u:Plane):Key:=((line p N u.1,a (line p N u.1)),u.2)
def test (p:Raw) (N:ℝ) (a:Coeff→Plane) (u:Plane):= -passage (k p N a u)
variable {a:Coeff→Plane}
theorem first (he:a p.make=m):k p N a (0,x)=((p.make,m),x):=by simp [k,he]
theorem pulse (h:Family p M N) (ha:Open p m) (hx:x∈hits (field p.make) m)
    (hn:deriv (Confinement.delta (field p.make) m) x=0)
    (hb:AnalyticAt ℝ a p.make) (he:a p.make=m):0<deriv (fun t=>test p N a (t,x)) 0:=by
  let d:=spike p N
  let u:=fderiv ℝ a p.make d
  have ht:=flow p N 0
  have hu:=hb.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht (start ..).symm
  rw [map_neg] at hu
  have hv:HasDerivAt (fun t=>k p N a (t,x)) (-((d,u),0)) 0:=by
    rw [show (-((d,u),(0:ℝ)))=((-d,-u),0) by simp]
    exact (ht.prodMk hu).prodMk (hasDerivAt_const 0 x)
  have hd:=((passes ha.2.2.1 hx.1).1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hv (first he).symm).neg
  rw [map_neg,neg_neg] at hd
  exact (h.sign ha hx hn u).trans_eq hd.deriv.symm
theorem forbids (h:Family p M N) (ha:Open p m) (hx:x∈hits (field p.make) m)
    (hn:deriv (Confinement.delta (field p.make) m) x=0):
    ∀ᶠu in 𝓝 (((0:ℝ),m),x),u.1.1<0 → vel (line p N u.1.1) u.1.2=0 → u.2∉hits (field (line p N u.1.1)) u.1.2:=by
  obtain ⟨a,hb,hh⟩:=Surge.Fold.Curve.branches ha.zero (ha.room h).det.ne'
  have hp:AnalyticAt ℝ (fun u:Plane=>line p N u.1) (0,x):=(grade p N).contDiffAt.analyticAt.comp analyticAt_fst
  have hk:AnalyticAt ℝ (k p N a) (0,x):=(hp.prod (hh.comp_of_eq hp (start ..))).prod analyticAt_snd
  have hv:AnalyticAt ℝ (test p N a) (0,x):=((passes ha.2.2.1 hx.1).1.comp_of_eq hk (first hb.start)).neg
  let D:=Confinement.delta (field p.make) m
  have negD (g:ℝ→ℝ):deriv (-g)= -deriv g:=by
    funext z
    rw [show (-g)=fun s=>(-1:ℝ)*g s by ext;simp,deriv_const_mul_field]
    simp
  have hd:deriv (deriv (-D)) x<0:=by
    have hu:=h.curves ha hx hn
    rw [iteratedDeriv_succ,iteratedDeriv_one] at hu
    rw [negD,negD]
    exact neg_neg_of_pos hu
  have ho:∀ᶠ y in 𝓝 x,test p N a (0,y)≤0:=by
    simp only [test,first hb.start,passage]
    exact ChamberInputs.local_maximum (D:= -D) ((hx.1.regular ha.2.2.1).1.sub analyticAt_id).neg
      (neg_eq_zero.mpr hx.2) (by rw [negD,Pi.neg_apply,show deriv D x=0 from hn,neg_zero]) hd
  have hu:=ChamberInputs.disappears hv ho (pulse h ha hx hn hh hb.start)
  let z:=(((0:ℝ),m),x)
  have h₁:ContinuousAt (fun u:(ℝ×Plane)×ℝ=>(u.1.1,u.2)) z:=by fun_prop
  have h₂:Tendsto (fun u:(ℝ×Plane)×ℝ=>(line p N u.1.1,u.1.2)) (𝓝 z) (𝓝 (p.make,m)):=by
    have hc:=(((grade p N).continuous.comp continuous_fst.fst).prodMk continuous_fst.snd).tendsto z
    simpa [z] using hc
  filter_upwards [h₁.eventually hu,h₂.eventually hb.unique] with u hh hj hf he hr
  have he':a (line p N u.1.1)=u.1.2:=hj he
  have hy:=hh hf
  simp only [test,k,passage,he',hr.2,neg_zero,lt_self_iff_false] at hy
end Chambers.Rock.Spring