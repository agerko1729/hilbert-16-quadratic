import AscendDuneHeel261
import AscendDuneSounding261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} {b : Bool}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}

namespace Sail
open Equal (Level Sound)
open Shelf (room grade)
open Bautin.Sky.Press (V)
variable {a r s t:ℝ}
theorem cruise (h:Anchor f v) (ha:(param v).A<a)
    (hr:∀s∈Icc (param v).A a,room (param v) s≠0)
    (hh:∀s∈Ioc (param v).A a, room (param v) s*((param v).q*s-(param v).k)<0 ∨
      (Balance.u (param v)<0 ∧ s=Balance.m₀ (param v))) :
    Anchor f (chart (param v) a) := by
  let c:=param v
  have hv:=h.level
  have hm: Anchor f (chart c c.A) := by rw [start hv,Shelf.record];exact h
  apply Duets.forever (Q:=fun t=>Anchor f (chart c t)) hm _ _ a ⟨ha.le,le_rfl⟩
  · intro t ht hk
    filter_upwards [(reg hv.toSun (hr t ht)).eventually hk.near] with s hs he
    exact hs rfl h.tie
  intro t ht hs
  have hu:=hv.pos.trans ht.1
  have hp:=level hv hu
  have hk:=arrived_left ht.1 (reg hv.toSun (hr t (Ioc_subset_Icc_self ht)))
    (fun r hr=>(hs r hr).visits)
  refine ⟨hk,hp.tie,?_⟩
  rcases hh t ht with hf|⟨hf,hm⟩
  · have hy:=advance hv h.level.pos ht.1 hf (fun s hs'=>(hs s hs').good)
    have hc:=safe hv hy hu ht.1 hf (fun s hs'=>(hs s (Ioo_subset_Ico_self hs')).moor)
    exact hk.touch.berth hy rfl hc hp.tie.le
  have hm:(line c t).A=Balance.m₀ (line c t):=hm
  have hz:=Equal.central hp hf.le hm
  have hd:Balance.Stable (line c t) true:=⟨hf,by rw [hm,sub_self,zero_mul]⟩
  have hc:=Sheet.fresh (v:=chart c t) hz rfl hp.tie (Balance.miss hp hd)
  exact hk.touch.berth hz rfl hc.nocircuit hp.tie.le

theorem cross (h:Sun c):c.q*room c (Balance.m₀ c)= -Balance.u c := by
  have hq:=h.left
  unfold Balance.m₀ room Balance.u Params.k;field_simp;ring
theorem Anchor.down (h:Anchor f v) (hu:Balance.u (param v)<0) : Balance.Home true f := by
  let c:=param v
  rcases le_or_gt (Balance.m₀ c) c.A with ha|ha
  · exact h.left hu ha
  have hk:0<room c (Balance.m₀ c):=pos_of_mul_pos_right
    ((cross h.good.toSun).trans_gt (neg_pos.mpr hu)) h.good.left.le
  have hd (s) (hs:s≤Balance.m₀ c):0<room c s:=hk.trans_le
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hs h.good.k_pos.le) _)
  have hj:Anchor f (chart c (Balance.m₀ c)):=by
    apply cruise h ha (fun s hs=>(hd s hs.2).ne')
    intro s hs
    rcases hs.2.eq_or_lt with he|he
    · exact .inr ⟨hu,he⟩
    exact .inl (mul_neg_of_pos_of_neg (hd s hs.2)
      (sub_neg.mpr (by rw [mul_comm];exact (lt_div_iff₀ h.good.left).mp he)))
  exact hj.left hu le_rfl
theorem Anchor.up (h:Anchor f v) (hu:0<Balance.u (param v)) (ha:(param v).A<a) :
    Anchor f (chart (param v) a) := by
  let c:=param v
  have hs:=h.large hu
  have hk:room c (Balance.m₀ c)<0:=neg_of_mul_neg_right
    ((cross h.good.toSun).trans_lt (neg_neg_of_pos hu)) h.good.left.le
  have hd (s) (hx:c.A≤s):room c s<0:=
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (hs.le.trans hx) h.good.k_pos.le) _).trans_lt hk
  apply cruise h ha (fun s hs=>(hd s hs.1).ne)
  intro s hx
  exact .inl (mul_neg_of_neg_of_pos (hd s hx.1.le)
    (sub_pos.mpr (by rw [mul_comm];exact (div_lt_iff₀ h.good.left).mp (hs.trans hx.1))))
end Sail
end Chambers.Ascend.Dune
