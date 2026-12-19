import SkiesCypressProfile261
import SkiesCypressHeight261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Cypress
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.Variation (κ b₀)
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight)
open Ascend.Joint
open Ascend.Motion (col)
open Bautin.Sky.Press (V)
open FourCycles
open Yew (pull mass)
variable {m:Maps} {p:Params} {D:Point→ℝ} {u:Point} {x y d e:ℝ}

variable {t:ℝ}

abbrev Signal:=Point×Plane
def par (p:Params) (z:Signal):=fit p z.1.2
def vector (p:Params) (z:Signal):=pull (par p z) z.2.1 z.2.2
def Y (m:Maps) (z:Signal) (t:ℝ):=(m.run z.1 t).2
def pace (m:Maps) (p:Params) (z:Signal) (t:ℝ):=((par p z).field.eval (m.run z.1 t)).2
def last (m:Maps) (p:Params) (D:Point→ℝ) (z:Signal) (a:ℝ):=endpt m (par p z) D z.1 z.2.1 z.2.2 a
def surplus (m:Maps) (p:Params) (z:Signal) (t a:ℝ):=worth m (par p z) z.1 z.2.1 z.2.2 t a
abbrev Shape (m:Maps) (p:Params) (D:Point→ℝ) (z:Signal):=Profile m (par p z) D z.1 z.2.1 z.2.2
variable {z:Signal} {a:ℝ}
structure Critical (m:Maps) (p:Params) (D:Point→ℝ) (z:Signal):Prop where
  reg:Regular m p D z.1
  area:Area (par p z)
  q:0<p.q
  active:0<κ (par p z)
  low:Y m z 0<(par p z).A
  zero:D z.1=0
  neutral:col D rad z.1=0
  level:col D (vector p z) z.1=0
def relate (z:Signal×ℝ):ℝ×Point:=(z.2,z.1.1)
theorem relate_ct:Continuous relate:=by unfold relate;fun_prop
namespace Critical
variable (h:Critical m p D z)
include h
theorem κ_ct:ContinuousAt (fun z:Signal=>κ (par p z)) z:=by
  have ha:0<z.1.2.1:=h.area.pos
  have hq:=h.q
  simp only [κ,Params.R,Params.xNull_eq,Params.t,par,fit]
  fun_prop (disch:=positivity)
theorem vec:ContinuousAt (vector p) z:=by
  have ha:0<z.1.2.1:=h.area.pos
  have hq:=h.q
  have hk:=h.κ_ct
  change ContinuousAt (fun z=>vector p z) z
  simp only [vector,Yew.pull,Basin.compete,Joint.pure,base,Params.direction,b₀,Variation.lam,Params.k,Params.t,par,fit]
  fun_prop (disch:=positivity)
theorem mtime:ContinuousAt (fun z:Signal=>m.time z.1) z:=
  h.reg.dtime.continuousAt.comp_of_eq (continuousAt_fst (p:=z)) rfl
theorem run_ct (ht:t∈Icc 0 (m.time z.1)):ContinuousAt (fun x:Signal×ℝ=>m.run x.1.1 x.2) (z,t):=
  (h.reg.smooth t ht).continuousAt.comp (f:=relate) (x:=(z,t)) relate_ct.continuousAt
theorem W (ht:t∈Icc 0 (m.time z.1)):ContinuousAt (fun x:Signal×ℝ=>normW m (par p x.1) x.1.1 x.2) (z,t):=
  (W_ct h.reg ht).comp (f:=relate) (x:=(z,t)) relate_ct.continuousAt
theorem F (ht:t∈Icc 0 (m.time z.1)):ContinuousAt (fun x:Signal×ℝ=>(par p x.1).field.eval (m.run x.1.1 x.2)) (z,t):=by
  have hz:=h.run_ct ht
  simp only [Field.eval,Params.field,Poly.eval,par,fit,div_eq_mul_inv];fun_prop
theorem cost_ct (ht:t∈Icc 0 (m.time z.1)):
    ContinuousAt (fun x:Signal×ℝ=>cost m (par p x.1) x.1.1 x.1.2.1 x.1.2.2 x.2) (z,t):=by
  have hF:=h.F ht
  have hZ:=h.run_ct ht
  have hq:=h.q
  have ha:0<z.1.2.1:=h.area.pos
  have hv:ContinuousAt (fderiv ℝ m.z) (t,z.1):=(show ContDiffAt ℝ 1 _ _ from (h.reg.smooth t ht).fderiv_right (by norm_num)).continuousAt
  have hg:ContinuousAt (fun x:Signal×ℝ=>m.column x.1.1 (pull (par p x.1) x.1.2.1 x.1.2.2) x.2) (z,t):=
    (hv.comp (f:=relate) (x:=(z,t)) relate_ct.continuousAt).clm_apply (continuousAt_const.prodMk
      (h.vec.comp_of_eq (continuousAt_fst (p:=(z,t))) rfl))
  have hb:ContinuousAt (fun x:Signal×ℝ=>(Variation.B (par p x.1)).eval (m.run x.1.1 x.2)) (z,t):=by
    simp only [Variation.B,Variation.lam,Params.t,par,fit,Poly.eval]
    fun_prop (disch:=positivity)
  unfold cost wedge
  have hi:ContinuousAt (fun x:Signal×ℝ=>1+(par p x.1).A) (z,t):=by unfold par fit;fun_prop
  have he:1+(par p z).A≠0:=(add_pos zero_lt_one h.area.pos).ne'
  exact (((hF.fst.mul hg.snd).sub (hF.snd.mul hg.fst)).add (((hF.fst.mul hZ.snd).sub (hF.snd.mul hZ.fst)).div hi he)).add hb
end Critical
end Chambers.Skies.Median.Haven.Cypress