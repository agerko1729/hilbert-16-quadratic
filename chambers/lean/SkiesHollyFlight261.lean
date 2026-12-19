import SkiesHollyGuide261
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

namespace Hill
variable (h:Hill v p m y d)
include h

open Bautin.Sky (Flight Mantle res)
theorem no_flight (hs:s<t) (hk:Alone (climb p d s) (guide p d s)):
    ¬Nonempty (Flight (climb p d t)):=by
  rintro ⟨u⟩
  have hr:∀y,0<y→ res (climb p d s) (u.tangent y) y<u.ratioTerm y*Flight.run (climb p d s) (u.tangent y) y:=by
    intro y hy
    have he:u.ratioTerm y*Flight.run (climb p d s) (u.tangent y) y=res (climb p d t) (u.tangent y) y:=
      div_mul_cancel₀ _ (u.run_pos hy).ne'
    rw [he]
    have hr (a b:ℝ):res (climb p d a) b y=res p b y+a*(d+y):=by
      simp only [res,Bautin.Sky.off,Bautin.Sky.dip,Bautin.Sky.g,Params.k,climb];ring
    rw [hr,hr]
    linarith only [mul_lt_mul_of_pos_right hs (add_pos h.dir.1 hy)]
  have h₁:2*(climb p d s).k*Bautin.Sky.slope u.b<1:=(u.north.shape (sub_pos.mpr u.good.upper) u.good.endneg).2.2.1
  let w:Mantle (climb p d s):=⟨hk.span.sun,_,h₁,u.tangent,u.ratioTerm,fun hy=>u.tangent_rate hy,
    u.tangent_bound,u.ratio_bound,u.end_high,u.ratioTerm_high,hr⟩
  let b:=hk.toVessel.bay
  apply Dune.no_mantle b hk.span.finite hk.climbs w
  apply pos_of_mul_pos_left _ hk.pos.le
  change 0<(w.path (guide p d s).2-(guide p d s).1)*(guide p d s).2
  rw [←w.span_eq _ hk.pos,w.span_run,←evalu,b.zero,Prod.snd_zero,sub_zero]
  exact u.run_pos hk.pos

theorem move (ht:t∈Icc 0 (peak p d)):Move v (climb p d) (guide p d) t:=by
  refine ⟨h.band ht,((climb_ct p d).prodMk h.ct).continuousAt,?_⟩
  intro hh
  obtain ⟨s,hs,hv⟩:=(hh.and self_mem_nhdsWithin).exists
  exact h.no_flight hv hs
end Hill
end Chambers.Skies.Median.Haven.Holly