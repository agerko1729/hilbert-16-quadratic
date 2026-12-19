import SurgeBasin261
import AscendValeStream261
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
theorem contain (b:Book v) (h:(field v.1.1).PeriodicOrbit G) (hv:point v∈G)
    (ht:t∈Icc 0 (b.τ v)):b.run t∈G:=by
  rcases h with ⟨z,hz,_,_,rfl⟩
  obtain ⟨s,hs⟩:=hv
  have hu (t:ℝ) (_:t∈Icc 0 (b.τ v)):HasDerivAt (fun t=>z (t+s)) ((field v.1.1).eval (z (t+s))) t:=by
    have a:=(hz (t+s)).scomp t ((hasDerivAt_id' t).add_const s)
    rw [one_smul] at a
    exact a
  exact ⟨t+s,FourCycles.Field.segment_unique hu (fun _ h=>b.dz h) (by simp [hs,b.beginRun]) ht⟩
open Basin.Vale.Scalar (air air_D air_pos channel channel_D channel_start stream_up)
def gate (N B y:ℝ):=B*(y-N)
def inside (M N y:ℝ):=0<y ∧ 0<(y-N)*(M-N)
def depth (M N B k y:ℝ):=air k y*channel M k (gate N B) y
def gain (M N B y:ℝ):=(y-M)*gate N B y/y
variable {B k:ℝ}
theorem smooth (N B:ℝ):ContDiff ℝ 2 (gate N B):=by unfold gate;fun_prop
theorem depth_D (hM:0<M) (hy:0<y):
    HasDerivAt (depth M N B k) (gate N B y+k*depth M N B k y/y) y:=by
  apply ((air_D (k:=k) hy).fun_mul (channel_D (k:=k) hM (fun _ _=>(smooth N B).contDiffAt) hy)).congr_deriv
  unfold depth
  have he:=air_pos k y
  field_simp;ring
theorem overlap (hy:inside M N y) (hb:B≠0) (hs:s∈uIcc M y):0<gate N B y*gate N B s:=by
  have hh:0<(y-N)*(s-N):=by
    rcases mul_pos_iff.mp hy.2 with h|h
    · exact mul_pos h.1 (sub_pos.mpr ((lt_min (sub_pos.mp h.2) (sub_pos.mp h.1)).trans_le hs.1))
    exact mul_pos_of_neg_of_neg h.1 (sub_neg.mpr (hs.2.trans_lt (max_lt (sub_neg.mp h.2) (sub_neg.mp h.1))))
  unfold gate
  nlinarith only [mul_pos (sq_pos_of_ne_zero hb) hh]
theorem fertile (hM:0<M) (hy:inside M N y) (hb:B≠0) (hn:y≠M):
    0<gain M N B y*depth M N B k y:=by
  let c:=fun s=>gate N B y*channel M k (gate N B) s
  have h₀:c M=0:=by simp [c,channel_start]
  have up {l r:ℝ} (hl:0<l) (hr:l<r) (hs:Icc l r⊆uIcc M y):c l<c r:=by
    apply stream_up (fun z hz=>(channel_D (k:=k) hM (fun _ _=>(smooth N B).contDiffAt) hz).const_mul (gate N B y)) hl hr
    intro z hz
    rw [←mul_div_assoc]
    exact div_pos (overlap hy hb (hs (Ioo_subset_Icc_self hz))) (air_pos k z)
  have ht:0<(y-M)*c y:=by
    rcases hn.lt_or_gt with h|h
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr h) ((up hy.1 h (by rw [uIcc_of_ge h.le])).trans_eq h₀)
    exact mul_pos (sub_pos.mpr h) (h₀.symm.trans_lt (up hM h (by rw [uIcc_of_le h.le])))
  rw [show gain M N B y*depth M N B k y=((y-M)*c y)*air k y/y by unfold gain c depth;ring]
  exact div_pos (mul_pos ht (air_pos k y)) hy.1
end Chambers.Rock.Spring