import QuayOrdered261
import SctJumpChange261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Quay
open FourCycles Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
open Ascend.Basin.Vale (Pin echo)
variable {p:Params} {m:Plane} {x y s t l r L I J:ℝ} {a:Patch→Plane} {u v d:Patch} {f:Coeff}
open Sct.Jump (Site Node F decode D dr dr_eq Hit returns window)
open Sct.Jump.Shoal.Keel (Shelf Visits)
open Sct.Jump (B Knot)
open Sct.Jump.Wire.Flex (Panel)
variable {c:Knot v} {z:ℝ}
open Sct.Jump.Reed (lane begin analytic derivative)
open Sct.Jump (scalar)
open Sct.Jump.Reed (edge alpha value)
open FourCycles.Restoration Ascend.Motion
open ChamberSourceVariation (ray)
open Sct.Jump (g g₀ g_smooth view_eq ratio_eq cols)
open Sct.Jump (Guide Rising tune tune_zero)

namespace Strong
variable (k:Peak v a) (ha:0<(decode v).α)
include k ha
theorem gain (u:Critical a v y) (b:ℝ):
    col (D a) (tune v b) (y,v)=(b-Sct.Jump.score a v y)*col (D a) B (y,v):=by
  have hm:=(response k ha u).1
  rw [sub_mul,Sct.Jump.score,div_mul_cancel₀ _ hm.ne']
  unfold tune col
  rw [map_add,map_neg,map_smul,smul_eq_mul];ring
theorem pivot (u:Critical a v x) (hu:iteratedDeriv 2 (scalar a v) x=0):
    0<Q (D a) (x,v) (tune v (Sct.Jump.score a v x)) Sct.Jump.rad:=by
  have ht:=(response k ha u).2 hu
  rw [Q_symm (k.at_hit u.1)]
  unfold tune Motion.Q;rw [map_add,map_neg,map_smul,smul_eq_mul]
  unfold Motion.Q at ht;linarith only [ht]
theorem guide (he:Critical a v x) (hf:iteratedDeriv 2 (scalar a v) x=0):
    ∃g:Guide a v x,Rising v g.path:=by
  have hr:=k.at_hit he.1
  have hb:=(response k ha he).1.ne'
  let c:=Sct.Jump.score a v x
  obtain ⟨g⟩:=Ascend.Motion.fix hr (tune v c) B hb
  have hh : col (D a) (tune v c) (x,v)=0:=by rw [gain k ha he,sub_self,zero_mul]
  have ht:=g.velocity hr hb
  rw [hh,zero_div,zero_smul,sub_zero] at ht
  have hu : ∀ z,(g.path z).1=z.1.1:=by
    intro z;simp [Fix.path,travel,tune_zero,B]
  refine ⟨⟨g.path,_,tune_zero v c,g.smooth,g.begins,ht,?_,?_,fun _=>pivot k ha he hf,?_⟩,?_⟩
  · intro y hy h
    rw [gain k ha hy]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr (order k ha hy he h)) (response k ha hy).1
  · intro y hy h
    rw [gain k ha hy]
    exact mul_pos (sub_pos.mpr (order k ha he hy h)) (response k ha hy).1
  · intro _
    filter_upwards [g.level] with z hz
    rw [←hu z,Prod.mk.eta];exact hz
  intro z;change (g.path z).2.1=_ ∧ (g.path z).2.2.1=_
  simp [Fix.path,travel,tune,Sct.Jump.Y,B,Ascend.Y,sub_eq_add_neg]
omit ha
theorem rise (g:Guide a v x) (hu:Critical a v x):
    ∀ᶠ w : ℝ×(Node×ℝ) in 𝓝 (x,((x,v),0)),0<w.2.2 → dr a (w.1,w.2.1.2)<dr a (w.1,g.aim w.2):=by
  have h:=k.at_hit hu.1
  apply g.improves (k.at_slope hu.1)
  have hd:=col_D (a:=Sct.Jump.rad) h (g.lifting x) (by simp)
  rw [show deriv (fun t=>dr a (x,g.aim ((x,v),t))) 0=_ from hd.deriv]
  exact g.slope hu
end Strong
end Chambers.Quay
