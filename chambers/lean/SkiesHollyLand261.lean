import SkiesHollyRunway261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Holly
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)
open Larch (Bank Proper Sap Grove)

variable {m:Plane} {I J L R:ℝ}
open FourCycles FourCycles.One.Stable
open FourCycles.Confinement (disk_return horiz)
open Vale (Core Under)

variable {b:ℝ}

open Sycamore (Twin Plot Banked Pass)
variable {g:ℝ→Params} {t s:ℝ} {n:ℝ→Plane}

variable {a r u:ℝ}

variable {d:ℝ}

open Chambers.Affine Trine Coast
variable {w:Data}
theorem depart (h:v.Placed p w) (hm:Chambers.Hopf.SimpleMark (model p) (vertex p))
    (hg:Chambers.Hopf.first (model p) (vertex p)≠0) (hk:Ash.holds 1 f (model p,vertex p))
    (hl:v.left<0):Aim f:=by
  obtain ⟨b,hb,hj⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp (runway h hm hg hk)
  obtain ⟨t,ht,he⟩:=exists_between (show 0<b from hb)
  obtain ⟨ha,hs⟩:=hj ⟨ht,he⟩
  have hp:Through (atRate w t):=by
    intro s hv
    rw [route,rt,reset]
    exact (hj ⟨mul_pos hv.1 ht,(mul_le_of_le_one_left ht.le hv.2).trans_lt he⟩).1.1.reg
  have hv:atRate (atRate w t) 0=w:=by rw [reset,weak_zero h.h h.weak]
  have hz:Plain (atRate w t):=by
    obtain ⟨u,_,hu⟩:=h.order_sign
    refine ⟨right_ne_zero_of_mul (hu.symm.trans_ne hg),?_⟩
    rw [eve,hv,h.shear];exact mul_ne_zero hl.ne h.high.ne'
  have hn:¬neutral (atRate (atRate w t) 0).f:=by
    rw [hv]
    obtain ⟨k⟩:=Ash.passage h
    exact fun e=>hm.hyperbolic (k.push.orbital.carry_neutral (Bautin.neutral_scale k.time.ne e))
  exact Aim.prepend (Coast.reached ha hz hp hn) hs

theorem Band.land (h:Band v p m) (ht:p.field.trace m=0) (hg:grade p≠0)
    (hn:¬neutral (model p)) (he:¬circuit (model p)) (hk:Ash.holds 1 f (model p,m)):Aim f:=by
  obtain ⟨w,hw⟩:=h.install ht
  obtain ⟨_,rfl⟩:=h.toVessel.pole ht
  let q:=Larch.state hw
  have hu:Chambers.Hopf.SimpleMark (model p) (vertex p):=
    ⟨(evalu ..).symm.trans h.zero,by rw [←field_det,model_field];exact h.toVessel.det,
      (Ascend.trace ..).symm.trans ht,h.span.simple,h.span.sun.infinity,he,hn,
      fun x hx _ hv=>h.toVessel.only ((evalu ..).trans hx) ((Ascend.trace ..).trans hv)⟩
  apply depart hw hu _ hk h.prior
  have hj:=q.first
  rw [←q.grade] at hj
  exact right_ne_zero_of_mul (hj.trans_ne (mul_ne_zero q.pos.ne' hg))
end Chambers.Skies.Median.Haven.Holly