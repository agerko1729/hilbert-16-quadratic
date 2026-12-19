import AscendDuneGullyRates261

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
open Duets (Limits Free Stem)
variable {R : ℝ}

namespace Stream.Lowland
variable {t s l:ℝ}
variable (h:Initial c s)

local notation "V" => Bautin.Sky.Press.V
namespace Initial
include h
theorem velocity (hx:x∈Ioc 0 s):AD c s x=ell c s x*(V (line c s x)).1:=by
  have ha:=hx.1.trans_le (h.rangeA hx).1
  change AD _ _ _=ell c s x*(line c s x).direction.A
  rw [Shelf.step]
  change AD _ _ _=ell c s x*((1+c.q-c.k*A c s x)/(1+A c s x))
  rw [←h.room_eq]
  unfold AD ell eta;field_simp
set_option maxHeartbeats 1200000 in
theorem ve (hx:x∈Ioc 0 s):ED c s x=ell c s x*(V (line c s x)).2.1-2*x*CD c s x:=by
  have hp:=hx.1
  have ha:=hp.trans_le (h.rangeA hx).1
  have hq:=h.left
  change ED _ _ _=ell c s x*((1-2*c.q)*C c s x-E c s x/(1+A c s x))-2*x*CD c s x
  simp only [ED,E,PD,ell,eta,beta,P₀,P,CD,AD,Equal.skew,h.room_eq,Rock.L,ghost]
  unfold C cutoff Params.t Params.k
  dsimp;field_simp;ring
theorem etag (hx:x∈Ioc 0 s) (ht:C c s x∈Icc (c.C-c.θ) c.C):
    eta c s x*gauge (line c s x)=(A c s x-x)^2*CD c s x+eta c s x*gap c s x*W₁ (line c s x):=by
  obtain ⟨_,ha,hb⟩:=output c s x (h.ghost_sun hx ht)
  have hg:gauge (line c s x)=score₀ (ghost c s x) x+gap c s x*W₁ (line c s x):=by
    unfold gauge score₀ W₁
    rw [ha,hb,zero_add]
    change (c.k-c.q*A c s x)*beta c s x-c.k*(1+A c s x)^2*(ghost c s x).θ=
      (c.k-c.q*A c s x)*P₀ c s x-c.k*(1+A c s x)^2*(ghost c s x).θ+gap c s x*(c.k-c.q*A c s x)
    unfold beta;ring
  rw [hg,←h.drift hx]
  have hp:=hx.1
  unfold eta;field_simp
theorem vj (hx:x∈Ioo 0 s) (ht:C c s x∈Icc (c.C-c.θ) c.C):
    JD c s x=ell c s x*(V (line c s x)).2.2+x^2*CD c s x+eta c s x*gap c s x*W₁ (line c s x):=by
  let p:=line c s x
  have hr:Rest p:=(h.travel hx ht).2.2
  have hg:Shelf.grade p= -gauge p:=by
    rw [hr.grade]
    unfold score gauge
    rw [hr.pole]
    ring
  have hv:=Sail.rate_eq hr
  have ha:=hr.pos
  unfold Shelf.rate at hv
  rw [hg] at hv
  have hk:ell c s x*(V p).2.2+eta c s x*gauge p=
      -(2*p.C*p.A+p.e)*(ell c s x*(V p).1)-p.A*(ell c s x*(V p).2.1):=by
    change eta c s x*(1+p.A)*(V p).2.2+eta c s x*gauge p=
      -(2*p.C*p.A+p.e)*(eta c s x*(1+p.A)*p.direction.A)-p.A*(eta c s x*(1+p.A)*p.direction.e)
    field_simp at hv
    linear_combination eta c s x * hv
  have hh:=Ioo_subset_Ioc_self hx
  change ell c s x*(V (line c s x)).2.2+eta c s x*gauge (line c s x)=
    -(2*C c s x*A c s x+E c s x)*(ell c s x*(V (line c s x)).1)-A c s x*(ell c s x*(V (line c s x)).2.1) at hk
  rw [←h.velocity hh,h.etag hh ht] at hk
  rw [JD,h.ve hh];linarith only [hk]
end Initial
end Stream.Lowland

end Chambers.Ascend.Dune
