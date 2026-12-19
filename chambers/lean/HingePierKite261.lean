import HingePierMark261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Affine
open Ore.Gust (Vec raw power)
namespace Pier
variable {f g:Coeff} {m z w u v:Plane} {M N:Matrix2} {p q:Vec} {s t:ℝ}
open FourCycles (Params)
open Ascend.Basin (Mark Area)
open Bautin (model)
open Ascend (vertex omega)
variable {b:Params}
open Ascend (Base fit LeastSide)
variable {x y r:ℝ}
open Ascend (regular_ray fit_reg gapD rad)
open Ascend.Basin.Vale
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Ascend.Shelf (grade)

def shift (b:Params) (t:ℝ):=move b (-wind b 0) t
theorem same (b:Params) (t:ℝ):fit b (Ascend.base (shift b t))=shift b t:=rfl
theorem near (h:Mark b):Tendsto (fun t=>Ascend.base (shift b t)) (𝓝 0) (𝓝 (Ascend.base b)):=by
  have hd:=travel (tangent h 0).neg
  simpa only [shift,stay] using hd.continuousAt.tendsto
theorem moves (h:Mark b):Tendsto (fun t=>(model (shift b t),vertex (shift b t))) (𝓝 0) (𝓝 (model b,vertex b)):=by
  exact (((Ascend.fit_cont b).prodMk (mark_cont b)).tendsto (Ascend.base b)).comp (near h)
theorem lower (h:Mark b) (ht:0<t):(shift b t).A<b.A:=by
  change b.A+t*(-(wind b 0).1)<b.A
  rw [wind_A];exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ht (neg_neg_of_pos (div_pos (X_pos h.toArea) (add_pos zero_lt_one h.pos))))
theorem valid (h:Mark b) (hq:b.q<0):∀ᶠt in 𝓝 (0:ℝ),LeastSide (shift b t) ∧ (shift b t).R (shift b t).A=0 ∧
    vel (model (shift b t)) (vertex (shift b t))=0:=by
  filter_upwards [(near h).fst_nhds.eventually (lt_mem_nhds h.pos)] with t ht
  let u:=shift b t
  have hh:LeastSide u:=⟨ht,h.low,hq,h.theta⟩
  have hv:u.j-Ascend.ceiling u u.A u.e=0:=(tether (-wind b 0) b t).trans (sub_eq_zero.mpr h.ceiling.symm)
  have he:u.R u.A=0:=(Ascend.height_eq hh.hp).trans hv
  have hz:u.field.eval (vertex u)=0:=by rw [←sea_eq hh,sea,u.field_nullcline hh.pos.ne',he];rfl
  exact ⟨hh,he,(field_eval ..).symm.trans hz⟩
open Ascend Motion in
theorem collapse (h:Mark b) (hg:0<grade b) (hx:Cross b (vertex b) x)
    (hr:deriv (gap (model b) (vertex b)) x=0):∀ᶠt in 𝓝[>] (0:ℝ),gap (model (shift b t)) (vertex (shift b t)) x<0:=by
  let a:Base→Plane:=fun z=>vertex (fit b z)
  have ha:AnalyticAt ℝ a (Ascend.base b):=by
    change AnalyticAt ℝ (fun z:Base=>(-b.t,z.1)) _
    exact analyticAt_const.prod analyticAt_fst
  have hv:Cross b (a (Ascend.base b)) x:=hx
  have hD:DifferentiableAt ℝ (gapD b a) (x,Ascend.base b):=
    (regular_ray (fit_reg b).contDiffAt.analyticAt ha hv.ray hv.zero).1.differentiableAt
  have hd:col (gapD b a) rad (x,Ascend.base b)=0:=by rw [←Ascend.radial hD];exact hr
  have hu:=win_neutral h ha hv hd (i:=0) le_rfl hg
  have he:col (gapD b a) (0,-wind b 0) (x,Ascend.base b)<0:=by
    rw [show ((0:ℝ),-wind b 0)= -(0,wind b 0) by simp,col,map_neg];exact neg_neg_of_pos hu
  have hw:=(hasDerivAt_const (0:ℝ) x).prodMk (travel (tangent h 0).neg)
  have hy:HasDerivAt (fun t=>gap (model (shift b t)) (vertex (shift b t)) x)
      (col (gapD b a) (0,-wind b 0) (x,Ascend.base b)) 0:=
    hD.hasFDerivAt.comp_hasDerivAt_of_eq 0 hw (by rw [stay])
  have hh:=fell hy he
  rw [show shift b 0=b from stay ..,show gap (model b) (vertex b) x=0 from sub_eq_zero.mpr hx.fix] at hh
  exact hh

end Pier

end Chambers.Hinge
