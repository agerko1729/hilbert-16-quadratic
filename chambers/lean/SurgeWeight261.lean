import SurgeFence261
import SurgeDensity261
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
def W (v d:Key) (z:Plane):=Affine.wedge (vel d.1.1 z) (vel v.1.1 z)
theorem raw (ht:t∈Icc 0 (b.τ v)):HasDerivAt (b.N d)
    (tr v.1.1 (b.run t)*b.N d t+W v d (b.run t)) t:=by
  have hh:=(Retention.variation_rate (field v.1.1) (b.dz ht) (b.rates d ht)).neg
  convert! hh using 1
  · ext u
    simp [N,field_eval,Affine.wedge,FourCycles.wedge];ring
  simp [N,W,field_eval,field_trace,Affine.wedge,FourCycles.wedge];ring
theorem neutral (h:passage v=0) (hp:pace v=0) (hv:0<(V v).2):b.density (b.τ v)=1:=by
  let n:=b.N (0,1)
  have hh (u:ℝ) (hu:u∈uIcc 0 (b.τ v)):HasDerivAt (fun t=>b.density t*n t) 0 u:=by
    rw [uIcc_of_le b.pos.le] at hu
    apply ((b.dweight hu).fun_mul (b.raw (0,1) hu)).congr_deriv
    simp [W,vel,hom,Affine.wedge];ring
  have he:=intervalIntegral.integral_eq_sub_of_hasDerivAt (f':=fun _:ℝ=>0) hh intervalIntegrable_const
  have hf:=b.dates (0,1) h
  change n (b.τ v)-n 0=pace v*(V v).2 at hf
  rw [hp,zero_mul,sub_eq_zero] at hf
  rw [intervalIntegral.integral_zero,hf,show n 0=(V v).2 from b.ordinate,b.startWeight,one_mul] at he
  nlinarith only [he,hv]
variable {R:Plane→ℝ}
def offset (k:Cob v.1.1 (fun z=>W v d z-R z)) (t:ℝ):=b.density t*(b.N d t-k.B (b.run t))
theorem balance (k:Cob v.1.1 (fun z=>W v d z-R z)) (ht:t∈uIcc 0 (b.τ v)):
    HasDerivAt (b.offset d k) (b.density t*R (b.run t)) t:=by
  rw [uIcc_of_le b.pos.le] at ht
  have hh:=b.dz ht
  rw [field_eval] at hh
  apply ((b.dweight ht).fun_mul ((b.raw d ht).fun_sub (k.rate _ _ hh))).congr_deriv
  simp only [comp_apply]
  ring
end Book
end Fold
end Chambers.Rock.Surge