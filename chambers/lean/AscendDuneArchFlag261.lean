import AscendDuneArchFlight261
import AscendTerraceDip261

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
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D
namespace Arch
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open FourCycles (Params)
open Channel (Drag Hitch)
open Bautin.Sky (Mismatch)
variable {v:Shelf.Site}

open FourCycles.One (largeRadius index)
variable {a b:ℝ}

open Dune.Course (Lift Track pace power coeff transport)
variable {g:ℝ→Params} {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}

open FourCycles Confinement
open Bautin.Sky.Flight (past)
open Chambers.Angle (spin)
variable {w:Space} {z:ℝ→Space} {u:Flight p}

variable {L R:ℝ}
theorem dip_stays (h:Good (param v)) (s:Ascend.Dip (param v) m L R):
    ∀ᶠw in 𝓝 v,∃a,Ascend.Dip (param w) a L R:=by
  obtain ⟨a,ha,hu,hz,_⟩:=Shelf.branch h.left s.hy s.he ((determinant ..).trans_gt (h.pure _ ((evalu ..).symm.trans s.he)))
  rw [←ha] at s
  filter_upwards [hz,Shelf.fixed_band h.left hu s.ret s.he,
    hu.continuousAt.snd.eventually_mem (Ioi_mem_nhds s.hy),
    (Shelf.fixed_ray h.left hu (s.ret _ ⟨le_rfl,s.lt.le⟩) s.he).eventually_mem (Iio_mem_nhds s.neg),
    (Shelf.fixed_ray h.left hu (s.ret _ ⟨s.lt.le,le_rfl⟩) s.he).eventually_mem (Ioi_mem_nhds s.pos)] with w he hr hy h₁ h₂
  exact ⟨_,he,hy,s.lt,hr,h₁,h₂⟩
theorem no_dip (h:Touch 1 false f (codeP p)) (hh:Good p) (hd:Ascend.Dip p m L R):False:=by
  have hu:Ascend.Dip (param (codeP p)) m L R:=by simpa
  obtain ⟨v,⟨a,z,hv⟩,b,hb⟩:=(h.rig.and_eventually (dip_stays (by simpa using hh) hu)).exists
  have he:=hv.toSun.upper_eq hv.pure hv.up hv.zero hb.hy hb.he
  rw [he] at hb
  obtain ⟨r,_,hr,hh⟩:=hb.repeller
  obtain ⟨x,hx,hy⟩:=hv.falls
  exact (hy r (hv.toGlass.ones hx hr).le hr).not_ge hh
theorem neg_first (hr:Rest p) (hs:Ascend.score p<0):Hopf.first (model p) (vertex p)<0:=
  neg_of_mul_neg_right (hr.first.trans_lt (mul_neg_of_pos_of_neg hr.pos hs)) (pow_nonneg hr.freq_pos.le 3)
def NoUpper (c:Params):=∀x,¬Cross c (vertex c) x
open FourCycles.Restoration FourCycles.One.Stable in
theorem clean (h:Near f c) (hn:NoUpper c):Hopf.Clean (model c) (vertex c):=by
  have hr:=h.toWeak.rest
  have he:=h.toGood.simple h.pole h.safe (fun _ hx=>(hn _ hx).elim) h.drag.lower
  refine ⟨he.zero,he.positive,he.trace,he.simple,he.infinite,he.nocircuit,?_,he.only⟩
  intro z T hT
  have hg:=hT.projects
  rw [model_field] at hg
  obtain ⟨m,hm,hs⟩:=Basin.encloses hg
  have hy:=h.drag.top hg
  have hp:0<m.2:=by
    obtain ⟨r,_,_,hv⟩:=launches hg hs
    have :=hy (hv true)
    simpa [upperHalfPlane,launch] using this
  rw [h.toSun.upper_eq h.pure (m:=vertex c) hr.pos hr.zero hp hm] at hs
  obtain ⟨u,_,hu,he⟩:=launches hg hs
  exact hn _ ⟨hr.zero,hr.pos,disk_return hg hs hr.zero (horiz c) hu (he true) _ ⟨hu,le_rfl⟩,
    periodic_fixed hg hs hr.zero (horiz c) hu (he true)⟩
def Blank (p:Params):=Ascend.score p<0∧NoUpper p
theorem Near.blank (h:Near f p) (hk:Blank p):Nurture 1 false (codeP p):=by
  have hg:Good (param (codeP p)):=by simpa using h.toGood
  apply hg.parent h.toWeak.rest.level (by simpa using clean h hk.2)
  simpa [sign] using neg_first h.toWeak.rest hk.1
end Arch

end Chambers.Ascend.Dune
