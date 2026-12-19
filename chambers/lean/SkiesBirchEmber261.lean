import AscendRimInward261
import SkiesBirchOffshore261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Birch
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

open FourCycles.Confinement (disk_return horiz periodic_fixed launches)
open Bautin.Sky (Rim Flight)
open FourCycles Saddle Restoration Confinement
variable {w:Trine.Data}
structure Ember (p:Params):Prop extends Rest p where
  angle:0<p.θ
  side:side p false
  neg:grade p<0
  cross:∃x,Cross p (vertex p) x
theorem Ember.surplus (h:Ember p):p.θ<p.β:=by
  obtain ⟨r,u⟩:=h.cross
  obtain ⟨d⟩:=upper_twoArcs u.L h.pos h.bank.ne'
    (fun t=>FourCycles.Confinement.upper_orbit u.periodic u.surrounds u.zero h.pos ⟨t,rfl⟩)
  exact Haven.surplus ⟨h.pos,h.left,h.k_pos,h.down,h.angle⟩ h.pole h.away (d.paired h.range)
theorem Ember.cool (h:Ember p):Cool p:=by
  have hw:=width h.toRest h.angle h.surplus.le h.side
  exact ⟨h.toRest,h.angle,hw,lean_angle h.toRest h.angle hw h.neg.le⟩
theorem Cool.expels (h:Cool p) (he:grade p<0∨Focused.strength p<5):Sct.Expels p.field (vertex p):=by
  by_contra hn
  have ha:=necessary h.small h.pole h.away h.toRest.zero h.pos hn
  rcases he with he|he
  · have hv:Mark p:=⟨ha,h.pole⟩
    apply he.not_ge
    rw [hv.grade]
    apply nonneg_of_mul_nonneg_right _ h.pos
    rw [←hv.first]
    exact mul_nonneg (pow_pos hv.freq_pos _).le hv.nonneg
  exact he.not_ge ha.strength
theorem up (h:Sct.Expels p.field (vertex p)) (hc:Cross p (vertex p) x):0<deriv (δ p.field (vertex p)) x:=by
  rw [delta_eq hc.ray hc.zero]
  obtain ⟨G,hG,hr⟩:=hc.ray.orbit hc.zero hc.fix
  have hk:launch (vertex p) x∈G:=(hG.symm ▸ mem_singleton _ : launch (vertex p) x∈G∩markRay (vertex p)).1
  rw [hr.periodic.eq_of_mem hc.periodic hk hc.launch_mem] at hr
  exact sub_pos.mpr (h _ hc.surrounds _ _ hr)
theorem Ember.up (h:Ember p) (hc:Cross p (vertex p) x):0<deriv (δ p.field (vertex p)) x:=
  Birch.up (h.cool.expels (.inl h.neg)) hc
theorem Ember.no_rim (h:Ember p):¬Nonempty (Rim p):=by
  rintro ⟨u⟩
  obtain ⟨x,hx⟩:=h.cross
  obtain ⟨y,_,hy,hd⟩:=(h.cool.dale h.side).rim_turns (h.cool.finite h.side) hx u
    (Wheel.rising_sign (h.up hx) (sub_eq_zero.mpr hx.fix)).1
  exact hd.not_gt (h.up hy)
theorem Ember.no_fire (h:Ember p):¬Nonempty (Flight p):=by
  rintro ⟨u⟩
  obtain ⟨x,hx⟩:=h.cross
  obtain ⟨y,_,hy,hd⟩:=(h.cool.dale h.side).turns (h.cool.finite h.side) hx u
    (Wheel.rising_sign (h.up hx) (sub_eq_zero.mpr hx.fix)).1
  exact hd.not_gt (h.up hy)
theorem Ember.outer (h:Ember p) (hw:v.Installed p w):Coast.Outer 1 w:=by
  obtain ⟨u,hu,he⟩:=origin hw
  have hv:0<ell w:=pos_of_mul_neg_right (he.symm.trans_lt h.neg) (neg_nonpos.mpr hu.le)
  obtain ⟨x,hx⟩:=h.cross
  have ha:=hw.Wake_iff.mpr ⟨_,hx.periodic⟩
  exact ⟨hw.h,hw.weak,hw.south,mul_pos zero_lt_one hv,Coast.Gust.heated_cycle hw.h hw.weak hw.south hw.m hv ha,
    unharmed hw h.cool h.no_fire,hw.m.ne⟩
end Chambers.Skies.Median.Haven.Birch