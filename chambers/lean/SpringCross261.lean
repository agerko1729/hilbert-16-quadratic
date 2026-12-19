import SpringSlope261
import SpringDitch261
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
open Basin.Vale.Scalar (air air_pos channel channel_D stream_up)
open Tests (chart)
open FourCycles.Perko.Chart (scaled scaled_velocity periodic_energy y_velocity)
variable {L:Loop (chart p).field}
namespace Family
variable (h:Family p M N)
include h
theorem zone (ha:inside M N x):0<gain M N p.B x ↔ 0<(x-M)*gate N p.B M:=by
  rw [gain,div_pos_iff_of_pos_right ha.1]
  rcases mul_pos_iff.mp (gate_cross ha h.law.nz) with hh|hh
  · simp [mul_pos_iff,hh.1,hh.2,hh.1.not_gt,hh.2.not_gt]
  simp [mul_pos_iff,hh.1,hh.2,hh.1.not_gt,hh.2.not_gt]
theorem marked (he:vel p.make m=0) (hy:0<m.2) (ht:0<tr p.make m):0<(m.2-M)*gate N p.B M:=
  (h.zone (h.center he hy ht)).mp ((shift h.law hy he) ▸ ht)
theorem south (hw:0<gate N p.B M) (hx:inside M N x) (hy:inside M N y) (hu:M≤x) (hv:x<y):
    tide p x<tide p y:=
  rising_tide h.law hx.1 hv (fun _ hs=>(h.zone (between hx hy (Ioo_subset_Icc_self hs))).mpr
    (mul_pos (sub_pos.mpr (hu.trans_lt hs.1)) hw))
theorem north (hw:gate N p.B M<0) (hx:inside M N x) (hy:inside M N y) (hu:y≤M) (hv:x<y):
    tide p x<tide p y:=
  rising_tide h.law hx.1 hv (fun _ hs=>(h.zone (between hx hy (Ioo_subset_Icc_self hs))).mpr
    (mul_pos_of_neg_of_neg (sub_neg.mpr (hs.2.trans_le hu)) hw))
theorem below (hw:0<gate N p.B M) (hd:Double p m):
    ∃ y,y<M ∧ M<m.2 ∧ tide p m.2≤tide p y ∧ ∀z∈Ico y m.2,0<well p z:=by
  have hu:=sub_pos.mp (pos_of_mul_pos_left (h.marked hd.1.zero hd.1.pos hd.2) hw.le)
  have hm:=h.center hd.1.zero hd.1.pos hd.2
  obtain ⟨y,hy,h₁|h₁⟩:=h.ditch hd
  · refine ⟨y,lt_of_not_ge (fun he=>h₁.2.1.not_gt (h.south hw hy hm he h₁.1)),hu,h₁.2⟩
  exact (h₁.2.1.not_gt (h.south hw hm hy hu.le h₁.1)).elim
theorem above (hw:gate N p.B M<0) (hd:Double p m):
    ∃ y,M<y ∧ m.2<M ∧ tide p y≤tide p m.2 ∧ ∀z∈Ioc m.2 y,well p z<0:=by
  have hu:=sub_neg.mp (neg_of_mul_pos_left (h.marked hd.1.zero hd.1.pos hd.2) hw.le)
  have hm:=h.center hd.1.zero hd.1.pos hd.2
  obtain ⟨y,hy,h₁|h₁⟩:=h.ditch hd
  · exact (h₁.2.1.not_gt (h.north hw hy hm hu.le h₁.1)).elim
  exact ⟨y,lt_of_not_ge (fun he=>h₁.2.1.not_gt (h.north hw hm hy he h₁.1)),hu,h₁.2⟩
end Family
end Chambers.Rock.Spring