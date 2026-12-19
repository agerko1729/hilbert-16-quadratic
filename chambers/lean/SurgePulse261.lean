import SurgeWeight261
import SurgeValue261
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
variable {R:Plane→ℝ}
theorem push (k:Cob v.1.1 (fun z=>W v d z-R z))
    (h:passage v=0) (hp:pace v=0) (hv:0<(V v).2)
    (hc:Continuous R) (hr:∀t∈Icc 0 (b.τ v),0≤R (b.run t))
    (hs:0<R (point v)):0<D v d:=by
  let Y:=fun t=>b.density t*R (b.run t)
  have hc':ContinuousOn Y (Icc 0 (b.τ v)):=fun t ht=>
    ((b.dweight ht).continuousAt.mul (hc.continuousAt.comp (b.dz ht).continuousAt)).continuousWithinAt
  have hpos:0<∫t in 0..b.τ v,Y t:=by
    apply intervalIntegral.integral_pos b.pos hc'
    · exact fun t ht=>mul_nonneg (Real.exp_pos _).le (hr t (Ioc_subset_Icc_self ht))
    exact ⟨0,left_mem_Icc.mpr b.pos.le,mul_pos (Real.exp_pos _) (b.beginRun.symm ▸ hs)⟩
  rw [←uIcc_of_le b.pos.le] at hc'
  have he:(∫t in 0..b.τ v,Y t)=b.offset d k (b.τ v)-b.offset d k 0:=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht=>b.balance d k ht) hc'.intervalIntegrable
  rw [he,offset,offset,b.neutral h hp hv,b.startWeight,one_mul,one_mul,b.stopRun h,b.beginRun,
    sub_sub_sub_cancel_right,b.dates d h] at hpos
  exact pos_of_mul_pos_left hpos hv.le
end Book
open Book (V W)
theorem transverse (ha:Area q C r) (he:vel (F q C r) m=0) (hy:0<m.2) (hx:0<x):
    0<(V ((F q C r,m),x)).2:=by
  rw [law] at he
  have ht:Q q r m=0:=congrArg Prod.snd he
  change 0<(vel (F q C r) (launch m x)).2
  rw [law]
  simp [Q,launch] at ht ⊢
  nlinarith only [ht,mul_pos hx hy]
theorem raises (z:Camp f q C r m) (hy:K r<m.2) (hx:x∈hits (field (F q C r)) m)
    (hn:deriv (Confinement.delta (field (F q C r)) m) x=0) (u:Plane):
    0<fderiv ℝ passage ((F q C r,m),x) ((dir q C r (contact q C r),u),0):=by
  let v:=((F q C r,m),x)
  let d:Key:=((dir q C r (contact q C r),u),0)
  let R:=fun z:Plane=>b r*(z.2-1)^2
  have he:(field (F q C r)).eval m=0:=(field_eval ..).trans z.zero
  let B:Book v:=(booked he hx.1).some
  have hh:Cob v.1.1 (fun z=>W v d z-R z):=(contact_sign z.area).some
  have h:=z.strong hy
  apply B.push d hh hx.2 ((speed he hx.1).trans hn) (transverse z.area z.zero z.top hx.1.pos)
    (by unfold R;fun_prop) (fun _ _=>mul_nonneg h.le (sq_nonneg _))
  have ha:=z.area.zone.trans hy
  simpa [R,point,v,launch] using mul_pos h (sq_pos_of_pos (sub_pos.mpr ha))
end Fold
end Chambers.Rock.Surge