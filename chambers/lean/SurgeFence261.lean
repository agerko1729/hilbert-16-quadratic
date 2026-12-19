import SurgeLine261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
open FourCycles Confinement One.Stable Ascend
variable {f:Coeff} {x:ℝ} {G:Set Plane}
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
namespace Fold
open Ascend.Basin.Shove (Key)
variable {v:Key} {t:ℝ}
namespace Book
variable (b:Book v) (d:Key)
def D (v d:Key):=fderiv ℝ passage v d
def V (v:Key):=vel v.1.1 (point v)
def N (t:ℝ):=Affine.wedge (b.col d t) (vel v.1.1 (b.run t))
theorem beginRun:b.run 0=point v:=b.start.self_of_nhds
theorem stopRun (h:passage v=0):b.run (b.τ v)=point v:=by
  change b.z _=_
  rw [b.final.self_of_nhds,h,←Prod.zero_eq_mk,add_zero]
theorem close (v d:Key):Tendsto (path v d) (𝓝 0) (𝓝 v):=by simpa using (stepping v d).continuousAt.tendsto
theorem dpoint (v d:Key):HasDerivAt (fun s=>point (path v d s)) (point d) 0:=by
  have h:HasDerivAt (fun s=>(path v d s).1.2) d.1.2 0:=(stepping v d).fst.snd
  have k:HasDerivAt (fun s=>(path v d s).2) d.2 0:=(stepping v d).snd
  exact h.add (k.prodMk (hasDerivAt_const 0 (0:ℝ)))
theorem atZero:b.col d 0=point d:=(b.along d (left_mem_Icc.mpr b.pos.le)).unique
  ((dpoint v d).congr_of_eventuallyEq ((close v d).eventually b.start))
theorem atEnd (h:passage v=0):
    b.col d (b.τ v)+fderiv ℝ b.τ v d • V v=point d+(D v d,0):=by
  have h₁:=right_mem_Icc.mpr b.pos.le
  have hu:=(b.nice _ h₁).differentiableAt (by norm_num) |>.hasFDerivAt
  have hn:=(hu.comp_hasDerivAt (b.τ v) ((hasDerivAt_const (b.τ v) v).prodMk (hasDerivAt_id' _))).unique (b.dz h₁)
  rw [field_eval,b.stopRun h] at hn
  have ht:=b.analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (stepping v d) (path_zero ..).symm
  have hp:=b.smooth.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (stepping v d) (path_zero ..).symm
  have hr:=hu.comp_hasDerivAt_of_eq 0 ((stepping v d).prodMk ht) (by simp)
  have hw:=(dpoint v d).add (hp.prodMk (hasDerivAt_const 0 (0:ℝ)))
  have he:=hr.unique (hw.congr_of_eventuallyEq ((close v d).eventually b.final))
  rw [show (d,fderiv ℝ b.τ v d)= ((d,0):Key×ℝ)+fderiv ℝ b.τ v d • ((0,1):Key×ℝ) by simp,
    map_add,map_smul,hn] at he
  exact he
theorem dates (h:passage v=0):b.N d (b.τ v)-b.N d 0=D v d*(V v).2:=by
  unfold N
  rw [b.stopRun h,b.beginRun,b.atZero,eq_sub_of_add_eq (b.atEnd d h)]
  dsimp [Affine.wedge,V]
  ring
theorem ordinate:b.N (0,1) 0=(V v).2:=by
  unfold N
  rw [b.atZero,b.beginRun]
  simp [point,launch,V,Affine.wedge]
end Book
end Fold
end Chambers.Rock.Surge