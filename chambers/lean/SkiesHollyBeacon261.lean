import SkiesHollyPort261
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

open Chambers.Affine
structure Vessel (p:Params) (m:Plane):Prop where
  span:Span p
  zero:p.field.eval m=0
  pos:0<m.2
structure Beacon (v:Deck) (p:Params) (m:Plane):Prop extends Vessel p m where
  go:v.fit p
  high:0<v.L p
  prior:v.left<0
  focus:p.field.trace m^2≤4*p.field.det m
namespace Vessel
variable (h:Vessel p m)
include h
theorem bay:Dune.Bay p m:=h.span.bay h.zero h.pos
theorem det:0<p.field.det m:=h.bay.positive
theorem roof:Bautin.Sky.Upper p:=by
  refine ⟨h.span.q,h.span.right,h.span.sun.g_pos,h.span.C,?_⟩
  intro x hx hy
  obtain ⟨he,hd⟩|⟨he,_⟩:=hx.2.2
  swap;exact he
  have hz:p.field.eval (affine x)=0:=(evalu ..).trans (finite_zero he.ne' hx.2.1).2
  have hp:0<(affine x).2:=lt_of_le_of_ne (div_nonneg hy he.le) (h.span.upper_zero hz).1.symm
  rw [←field_det,model_field,h.bay.unique _ hp hz] at hd
  exact (hd.not_gt h.det).elim
theorem only {a:Plane} (he:p.field.eval a=0) (ht:p.field.trace a=0):a=m:=by
  obtain ⟨hn,hr,hz⟩:=h.span.upper_zero he
  rw [hr,root,p.trace_nullcline hn h.span.range.2.2.2] at ht
  have hh:(a.2+1)*(a.2-p.A)=0:=by unfold Params.h at ht;field_simp at ht;linarith only [ht]
  rcases mul_eq_zero.mp hh with hk|hk
  · rw [show a.2= -1 by linarith] at hz
    exact (h.span.R_one.ne' hz).elim
  exact h.bay.unique _ ((sub_eq_zero.mp hk).symm ▸ h.span.pos) he
theorem finite (ht:p.field.trace m≠0):¬badFinite (model p):=by
  rintro ⟨x,hx,hd|⟨_,hd⟩⟩
  · exact h.span.simple x hx hd
  rw [←Ascend.trace] at hd
  rw [←evalu] at hx
  exact ht (h.only hx hd ▸ hd)
end Vessel
private theorem transport {F G:FourCycles.Field} (u:Conjugacy F G)
    (h:∀s,F.PeriodicOrbit s→Surrounds s m) (s:Orbit) (hs:G.PeriodicOrbit s):Surrounds s (u.map m):=by
  have he:=Conjugacy.surrounds_map u.map (h _ (u.symm.periodic hs))
  change Surrounds (u.map '' (u.map.symm '' s)) _ at he
  simpa [image_image] using he
namespace Beacon
variable (h:Beacon v p m)
include h
theorem vane:∃w,Nonempty (v.Vane p m w):=v.vane h.go h.span h.high h.prior h.zero h.pos h.focus
theorem offshore (hc:circuit (model p)):Nonempty (Bautin.Sky.Flight p):=by
  obtain ⟨w,⟨hw⟩⟩:=h.vane
  obtain ⟨N⟩:=network_of_circuit hc
  have hu:=h.toVessel.roof
  exact hu.flight (hu.west_knot h.pos.le (hw.control N).1)
theorem all {G:Orbit} (hg:p.field.PeriodicOrbit G):Surrounds G m:=by
  obtain ⟨w,⟨hw⟩⟩:=h.vane
  obtain ⟨j⟩:=hw.port
  rw [←model_field] at hg
  have he:=transport j.push.conjugacy (transport (clockChange w.f j.c j.time.ne)
    (wraps_closed hw.h hw.turns)) G hg
  change Surrounds G (act j.M w.q+j.u) at he
  rwa [j.point] at he
end Beacon
end Chambers.Skies.Median.Haven.Holly