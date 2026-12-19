import QuayChart261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Quay
open FourCycles Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
open Ascend.Basin.Vale (Pin echo)
variable {p:Params} {m:Plane} {x y s t l r L I J:ℝ} {a:Patch→Plane} {u v d:Patch} {f:Coeff}
open Chambers.Affine Rock.Marina
variable {L:Matrix2} {q B C:ℝ} {R:Offset.Raw}
theorem strong_chart (w:(Tests.chart R).Roots) (hs:Sharp R.q R.B R.C) (hy:0<m.2) (he:0<tr R.make m)
    (hw:w.change.scale<0) (hp:LeastSide w.params) (hc:Claim (model w.params) (act (Ascend.matrix w) m+0))
    (ho:(field f).cycles.encard=1) (hf:Sct.Jump.Close f (code w.params)):∃v,Harbor f v:=by
  let p:=w.params
  let n:=act (Ascend.matrix w) m+0
  have hn:0<n.2:=by unfold n;rw [Ascend.mat];exact Tests.Roots.mot w hy
  have hr:Corners.Room (model p) n:=by
    have hC:0<p.C:=div_pos hs.pos (sq_pos_of_ne_zero hs.2.2.2)
    exact ⟨Corners.ChamberTag hp.right hC rfl rfl rfl,(field_eval ..).symm.trans hc.1.1,(good_det hc.1).trans_eq (field_det ..)⟩
  have ht':p.field.trace n<0:=by
    rw [Ascend.trace,show tr (model p) n=_ from ((Ascend.push_model w).eigenvalues m).1,smul_tr]
    exact mul_neg_of_neg_of_pos hw he
  exact from_neutral ho hp hn ht' hr hc.2.2.1 hf
theorem from_beach (h:Beach f q B C L) (hs:Sharp q B C) (ht:0<Affine.trace L)
    (ho:(field (trans f)).cycles.encard=1):∃v,Harbor (trans f) v:=by
  obtain ⟨w,hw,hp,hc⟩:=h.strong hs ht
  have he:tr (Rock.Marina.raw q B C L).make (place L)=Affine.trace L:=by
    have he:=((Rock.Marina.slide q B C L).eigenvalues 0).1
    rwa [act_zero,zero_add,Rock.Marina.trace_zero] at he
  exact strong_chart (R:=Rock.Marina.raw q B C L) w hs h.up (he.symm ▸ ht) hw hp hc ho (lift_close w h hw)
end Chambers.Quay
