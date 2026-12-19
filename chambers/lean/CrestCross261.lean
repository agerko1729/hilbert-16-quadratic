import CrestTube261
import CrestTurn261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Crest
open FourCycles (Params Loop)
open Ascend.Basin (Area Patch code form)
open Chambers.Affine
variable {p:Params} {s z:Plane} {L:Loop p.field} {M:ℝ}
open Wheel Strand.March
variable {f:Coeff} {x:Plane} {G:Set Plane} {r:ℝ}
open Ascend.Basin.Turn
open FourCycles (Surrounds launch)
open FourCycles.One.Stable (Cross)
open ChamberFlightRadius (euclid diameterPair)
variable {m:Plane} {J:ℝ}

def ringSet (h:Cross p m r):Set Plane:=(fun z=>z-m) '' range h.L.z
theorem ring_iff (h:Cross p m r):x∈ringSet h ↔ x+m∈range h.L.z:=by
  constructor
  · rintro ⟨z,hz,rfl⟩;simpa using hz
  exact fun hx=>⟨x+m,hx,add_sub_cancel_right x m⟩
theorem ring_data (h:Cross p m r):
    (field (central p m)).PeriodicOrbit (ringSet h) ∧ Surrounds (ringSet h) 0:=by
  let j:=(translate h.zero).conjugacy
  have he:⇑j.map=(fun z:Plane=>z-m):=by
    funext z; change act Id2 z+ -m=z-m;rw [act_id,sub_eq_add_neg]
  have ht:(field (Bautin.model p)).PeriodicOrbit (range h.L.z):=h.periodic
  have ha:=j.periodic ht
  have hb:=FourCycles.Conjugacy.surrounds_map j.map h.surrounds
  rw [he] at ha hb
  refine ⟨ha,?_⟩
  simpa only [ringSet,sub_self] using hb

theorem guard (h:Cross p m r):Guard (central p m) (ringSet h):=by
  have hm:=FourCycles.enclosed_good h.surrounds h.zero
  have hh:=Ascend.Basin.centered_focus hm
  exact periodic_guard (Ascend.Basin.rotor hm h.pos)
    ((FourCycles.good_det hh).trans_eq (field_det ..)) (ring_data h).1 (ring_data h).2

open FourCycles FourCycles.Confinement FourCycles.One.Stable in
theorem same (h:Cross p m r) (hj:0<J) (hm:launch 0 J∈ringSet h):r=J:=by
  have he:launch m J∈range h.L.z:= by
    have ht:=(ring_iff h).mp hm
    rw [←launch_shift m J,sub_add_cancel] at ht;exact ht
  exact FourCycles.NestAnnulus.unique_hit h.L (horiz _) h.zero h.surrounds h.ray.pos hj h.launch_mem he

theorem away (he:p.field.eval m=0) (ht:0<p.field.det m) (hj:0<J):
    ∃ a>0,∀ᶠ w:Patch×Plane in 𝓝 (code p,m), ∀ r≥J,∀ h:Cross (form w.1) w.2 r,
      ∀ z∈ringSet h, a≤euclid z:=by
  obtain ⟨a,ha,h⟩:=ChamberFlightRadius.uniform (fun w:Patch×Plane=>form w.1) Prod.snd (code p,m)
    continuousAt_fst.snd.fst continuousAt_fst.fst.fst continuousAt_fst.fst.snd
    continuousAt_fst.snd.snd.fst continuousAt_snd he ht hj
  refine ⟨a,ha,?_⟩
  filter_upwards [h] with w hw r hr v z hz
  have hd:diameterPair (range v.L.z) J:=ChamberFlightConvergence.diameter_of_radius v.surrounds v.launch_mem (by
    rw [launch_shift]
    simpa [euclid,launch,Real.sqrt_sq (hj.trans_le hr).le] using hr)
  obtain ⟨x,hx,rfl⟩:=hz
  exact hw v.zero _ v.periodic (fun _=>hd) _ hx
end Chambers.Crest