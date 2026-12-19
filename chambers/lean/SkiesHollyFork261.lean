import SkiesHollyFlat261
import SkiesLarchSink261
import SkiesJetSink261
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

open Sycamore (Tile match_fit)

open Basin.Peak (tail tail_le)
open Motion (col col_reg)
open Joint (loc)

structure Top (v:Deck) (f:Coeff) (b:ℝ) (p:Params) (m:Plane) (y:ℝ):Prop extends Band v p m where
  area:Area p
  paid:Charge b p y
  edge:((base p,y),m)∈closure (valid v f b p)
  cap:Maximum v f b p
def Fork (p:Params) (m:Plane):=(Mark p∧m=vertex p∧grade p=0)∨∃x,Touch p m x∧Below p m x
theorem Series.fork (h:Series v f b p m y):Fork p m:=by
  let k:=h.drift
  obtain ⟨x,hr,hg⟩:=k.pick
  have hh:∀n,Below (fit p (k.coeffs n)) (k.tags n) (k.rad n):=fun n=>(h.valid n).meet.choose_spec.2
  rcases hr with ⟨rfl,ht⟩|hr
  · obtain ⟨he,hp⟩:=h.area.at_vertex h.zero h.pos ht
    have hz:=k.flat ht hg (fun n=>(k.meets n).strong (hh n))
    rw [he] at hz
    refine .inl ⟨hp,he,?_⟩
    have hv:=hp.first
    rw [hz,mul_zero,←hp.grade] at hv
    exact (mul_eq_zero.mp hv.symm).resolve_left hp.pos.ne'
  exact .inr ⟨x,hr,k.low hg hr hh⟩
theorem reach {w:Trine.Data} (h:Backing 1 1 w) (hn:¬Aim w.f):∃v b p m y,Top v w.f b p m y∧Fork p m:=by
  obtain ⟨v,p,m,hp⟩:=enter h hn
  obtain ⟨b,y,hy⟩:=hp.obtain
  obtain ⟨g,z,hz,_⟩:=hy.block hn
  obtain ⟨r,n,t,hm,⟨hs⟩⟩:=locate hz hn
  exact ⟨v,b,r,n,t,⟨hs.band,hs.area,hs.paid,hs.edge,hm⟩,hs.fork⟩
theorem reduce (k:∀v f b p m y,Top v f b p m y→Fork p m→False):Last.tally 1 3 1≤4:=by
  have hs {w:Trine.Data} (h:Branch (-1) 1 w):Coast.East w:=by
    by_contra hn
    obtain ⟨v,b,p,m,y,hv,hf⟩:=reach (Coast.as_backing h) hn
    exact k _ _ _ _ _ _ hv hf
  exact singles_bound positive_source positive_sink (fun w z h g=>(hs h).joins (hs g)) negative_sink
end Chambers.Skies.Median.Haven.Holly