import SpringDriver261
import SpringRange261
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
def Clear (p:Raw) (M N:ℝ):=∀G,(field p.make).PeriodicOrbit G→∀z∈G,inside M N z.2
theorem thrust (h:Law p M N) (ha:Clear p M N) (he:(field p.make).eval m=0) (ht:tr p.make m≠0)
    (hx:x∈hits (field p.make) m) (hn:deriv (Confinement.delta (field p.make) m) x=0) (u:Plane):
    0<fderiv ℝ passage ((p.make,m),x) ((spike p N,u),0):=by
  let v:=((p.make,m),x)
  let d:Key:=((spike p N,u),0)
  let b:Book v:=(Surge.Fold.booked he hx.1).some
  obtain ⟨G,hG,hr⟩:=hx.1.orbit he (sub_eq_zero.mp hx.2)
  have hg:point v∈G:=(hG.symm.subset (mem_singleton _)).1
  have hs (t:ℝ) (ht:t∈Icc 0 (b.τ v)):inside M N (b.run t).2:=
    ha G hr.periodic _ (contain b hr.periodic hg ht)
  have hh:inside M N m.2:=by simpa [Surge.Fold.point,v,launch] using ha G hr.periodic _ hg
  have hv:0<(Book.V v).2:=rising ((field_eval ..).symm.trans he) hh.1 hx.1.pos
  have hm:m.2≠M:=by
    intro hw;apply ht
    rw [shift h hh.1 ((field_eval ..).symm.trans he),hw];simp [gain]
  let P:=fun t=>b.density t*price p M N (b.run t)
  let A:=fun t=>b.density t*(b.N d t-amount p M N (b.run t))
  have dc:ContinuousOn P (Icc 0 (b.τ v)):=fun t ht=>((b.dweight ht).continuousAt.mul
    ((local_price h (hs t ht).1).comp (b.dz ht).continuousAt)).continuousWithinAt
  have da (t:ℝ) (ht:t∈uIcc 0 (b.τ v)):HasDerivAt A (P t) t:=by
    rw [uIcc_of_le b.pos.le] at ht
    have hj:=b.dz ht
    rw [field_eval] at hj
    apply ((b.dweight ht).fun_mul ((b.raw d ht).fun_sub (local_rate h (hs _ ht).1 hj))).congr_deriv
    dsimp only [P,Book.W,v,d,comp_apply];ring
  have hu:0<∫t in 0..b.τ v,P t:=by
    apply intervalIntegral.integral_pos b.pos dc
    · exact fun _ ht=>mul_nonneg (Real.exp_pos _).le (priced h (hs _ (Ioc_subset_Icc_self ht)))
    refine ⟨0,left_mem_Icc.mpr b.pos.le,?_⟩
    unfold P
    rw [b.startWeight,one_mul,b.beginRun]
    simpa [price,amount,Surge.Fold.point,launch,v] using fertile (k:=1+2*p.q) h.pos hh h.nz hm
  rw [←uIcc_of_le b.pos.le] at dc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt da dc.intervalIntegrable] at hu
  have hp:pace v=0:=(Surge.speed he hx.1).trans hn
  unfold A at hu
  rw [b.neutral hx.2 hp hv,b.startWeight,one_mul,one_mul,b.stopRun hx.2,b.beginRun,
    sub_sub_sub_cancel_right,b.dates d hx.2] at hu
  exact pos_of_mul_pos_left hu hv.le
end Chambers.Rock.Spring