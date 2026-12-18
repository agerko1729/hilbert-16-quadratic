import CoveVary261
import CoveOriented261

/-! Strict increase of the physical stable-minus-unstable
    splitting, restricted to the affine collision surface. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Cove
open FourCycles
variable {v:Site} {m:Plane} {p:Params} {z:ℝ}
open ChamberAffineSlow (column zeta velo)
variable {b:Plane} {c:Link b} {g:Site→Plane} {j:ℝ}
namespace Leg
variable (L:Trip g c j)
theorem actual (h:Chart b):fderiv ℝ L.height (map b) (tangent b)=(column (path L) 0).2:=by
  let v:=map b
  let H(w:Site×ℝ):=(L.g w).2
  have hk:=L.solve.self_of_nhds 0 L.pos
  have hd:DifferentiableAt ℝ H (v,0):=hk.1.differentiableAt.snd
  have hz:fderiv ℝ H (v,0) (0,1)=0:=by
    have hh:HasDerivAt (fun t:ℝ=>(v,t)) (0,1) 0:=(hasDerivAt_const (0:ℝ) v).prodMk (hasDerivAt_id' (0:ℝ))
    have he:HasDerivAt (fun s=>H (v,s)) (Wire.vert L (v,0)) 0:=hk.2.snd
    exact (hd.hasFDerivAt.comp_hasDerivAt 0 hh).unique he |>.trans (Wire.still L)
  have ht':HasFDerivAt H (fderiv ℝ H (v,0)) (v,L.time v):=by rw [L.base];exact hd.hasFDerivAt
  have hr:=ht'.comp v ((hasFDerivAt_id v).prodMk L.reg.differentiableAt.hasFDerivAt)
  change fderiv ℝ (H ∘ fun w=>(id w,L.time w)) v _=_
  rw [hr.fderiv]
  change fderiv ℝ H (v,0) (tangent b,fderiv ℝ L.time v (tangent b))=_
  rw [show (tangent b,fderiv ℝ L.time v (tangent b))=(tangent b,0)+fderiv ℝ L.time v (tangent b) • ((0,1):Site×ℝ) by simp,
    map_add,map_smul,hz,smul_zero,add_zero,column,derivative L h (by rw [mul_zero];exact L.pos),mul_zero]
  exact congrArg (fun u:Site×ℝ→L[ℝ]ℝ=>u (tangent b,0)) hk.1.differentiableAt.hasFDerivAt.snd.fderiv
end Leg
open Leg
theorem pressure (p:Board (map b) c) (h:Chart b):0<fderiv ℝ p.gap (map b) (tangent b):=by
  let l:=p.S.left
  let r:=p.S.right
  let A:=arc c h
  have hj:(-1:ℝ)^2=1:=by norm_num
  have hk:(1:ℝ)^2=1:=by norm_num
  obtain ⟨x,hx⟩:=limit l h hj (later c) (by simpa using tendsto_neg_atTop_atBot (G:=ℝ))
  obtain ⟨y,hy⟩:=limit r h hk (earlier c) (by simp only [one_mul];exact tendsto_id)
  have hp:A.Families (zeta (line r)) (velo (line r)) (zeta (line l)) (velo (line l)):=
    ⟨fun _ ht=>vary r h hk (by simpa using ht),fun _ ht=>vary l h hj (by simpa using ht),
      ⟨_,ray c h (earlier c)⟩,⟨_,ray c h (later c)⟩,⟨_,hy.fst_nhds⟩,⟨_,hy.snd_nhds⟩,⟨_,hx.fst_nhds⟩,⟨_,hx.snd_nhds⟩⟩
  let s:=column (path r) 0-column (path l) 0
  let u:=column (line r) 0-column (line l) 0
  have hm:=xsmall c h 0
  have he:u=tangentMap b (c.z 0) s:=by
    unfold u s
    rw [column_eq r h hk (by simp),column_eq l h hj (by simp),←map_sub,
      show (dir b,column (path r) 0)-(dir b,column (path l) 0)=(0,column (path r) 0-column (path l) 0) by simp,
      h.action hm]
  have hv:=A.physical hp
  change u.1*right b (c.z 0)-u.2*left b (c.z 0)<0 at hv
  have ht:detP u (tangentMap b (c.z 0) ((plan b).field.eval (c.z 0)))<0:=by
    rw [velocity c h]
    unfold detP;dsimp only
    have hp:0<pace c 0:=positive_scale c h 0
    linarith only [mul_neg_of_pos_of_neg hp hv]
  rw [he,h.reversed hm] at ht
  have hg:=pos_of_mul_neg_right ht (neg_nonpos.mpr (h.jac_pos hm).le)
  rw [c.turn,Params.field_nullcline _ (sub_pos.mpr c.positive).ne'] at hg
  have hh:s.2<0:=by
    unfold detP at hg
    simp only [mul_zero,zero_sub,neg_pos] at hg
    exact neg_of_mul_neg_left hg (ChamberLoopGeometry.bottom c).le
  rw [p.derivative]
  change 0<fderiv ℝ (l.height-r.height) (map b) (tangent b)
  rw [fderiv_sub l.analytic.differentiableAt r.analytic.differentiableAt,sub_apply,actual l h,actual r h]
  exact sub_pos.mpr (sub_neg.mp hh)
end Chambers.Sct.Jump.Shoal.Cove
