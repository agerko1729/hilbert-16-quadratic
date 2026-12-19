import AscendDuneWind261
import AscendDuneLaunch261
import AscendDuneSinkWeak261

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

variable {e:Bool}
theorem index_freq (hh:side b v.2.2.2) (ht:(param v).θ=0) : ∃ᶠw in 𝓝 v,w∈cell b e := by
  have hu:Continuous (move v) := by unfold move;fun_prop
  have hm:=hu.tendsto 0
  rw [move_zero] at hm
  intro hn
  obtain ⟨t,h,hn⟩ := ((Sheet.sign_freq e).and_eventually (hm.eventually hn)).exists
  exact hn ⟨hh,by simpa only [move_angle,ht,zero_add] using h⟩

theorem Good.signed (h:Good (param v)) (hh:side b v.2.2.2) :
    ∃m:Plane,0<m.2 ∧ (param v).field.eval m=0 ∧ side b ((param v).field.trace m) := by
  obtain ⟨m,hm,hy⟩ := h.toSun.forward
  rw [←Shelf.height_form,←height_eq h.toSun.range] at hh
  exact ⟨m,hy,hm,h.heat hy hm hh⟩

theorem Good.deviation (h:Good (param v)) (hh:side b v.2.2.2) (hc:¬circuit (model (param v))) :
    ∃ᶠw in 𝓝 v,(param w).θ=(param v).θ ∧ model (param w)∈U := by
  obtain ⟨m,hy,hz,ht⟩:=h.signed hh
  have he:(param v).field.trace m≠0 := by intro hr;simp [hr,side] at ht
  have hj:=Wind.often h.toSun (h.finite hy hz he) hc ⟨m,(trace ..) ▸ he⟩
  rwa [Shelf.record] at hj

theorem Arrives.over (h:Arrives n b e f v) (hg:Good (param v)) (hv:v.2.2.2=0) (ht:(param v).θ=0)
    (hc:¬circuit (model (param v))) (hk:Sustains n b e v) :
    ∃d,Stays n b f d ∧ side (!e) d.θ := by
  have hc := (Shelf.works hg.left).eventually
    (Limit.simple_no_circuit (fun _ hh=>(hg.pure _ hh).ne') hg.toSun.infinity hc)
  have hw := eventually_eventually_nhds.mpr (h.united hg.toSun hk)
  have hp := eventually_eventually_nhds.mpr hw
  obtain ⟨r,hr,hj,hl,hm⟩ := ((Sheet.sign_freq b).and_eventually
    ((Sheet.lift_reg hv).eventually (hg.near.and (hc.and hp)))).exists
  let u:=Sheet.lift v r
  have hh:side b u.2.2.2:=hr
  have hy:∀ᶠw in 𝓝 u,side b w.2.2.2 := continuousAt_snd.snd.snd.eventually (side_near hh)
  obtain ⟨w,⟨he,hu⟩,hg,hy,hj⟩ := ((hj.deviation hh hl).and_eventually (hj.near.and (hy.and hm))).exists
  have hi:(param w).θ=0:=he.trans ht
  have ha:Touch n b f w := ((index_freq hy hi).and_eventually hj).mono fun _ hx=>hx.2 hx.1
  obtain ⟨m,hy,hz,ht⟩:=hg.signed hy
  have hr:=hg.known hy hz ha.rig hu ht
  obtain ⟨d,hd,ht⟩:=hr.bias hi (!e)
  exact ⟨d,⟨hd.1,(Stays.limit hr ha).2.trans hd.2⟩,ht⟩

theorem Gulf.bridge (h:Rig 1 true c) (ht:c.θ<0) : ∃d,Stays 1 true (model c) d ∧ 0<d.θ := by
  obtain ⟨m,z,h⟩:=h
  obtain ⟨v,ha,he,hc,hs⟩:=Gulf.weak h ht
  obtain ⟨w,hw,hh,hm⟩:=Surge.reach ha.toGood he hc ha.well.region.theta (f:=model c) (by rwa [Shelf.record])
  have hu:=hm.sustains
  obtain ⟨_,hm,hv⟩:=hm
  exact hw.over hm.toGood hv hh hm.safe hu

end Chambers.Ascend.Dune
