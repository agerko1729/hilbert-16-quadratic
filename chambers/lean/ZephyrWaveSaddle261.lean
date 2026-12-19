import ZephyrWaveReady261
import AscendDuneSillRide261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {q0 : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} 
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

open Bautin.Sky (Tent res off g)
local notation "δ₀" => Bautin.Sky.dip
namespace Zephyr
variable {p:Params} {s w:ℝ}

namespace Tidepool
open Stream (P)
open Stream.Rill
open Arch.Arc.Loom (Scene)
open Slope (Peak)
open Slope.Ridge (pay)
variable {u d:Base} {t e T:ℝ} {i:Plane}
namespace Ridge
open Arch.Arc.Loom (Road Fold)
open Braid (Facet)
open Motion (col)
open Joint (loc)
variable {a:Scene p m} {k:Fold a x}
variable (r:Road k.value (codeP p)) (d:Base)
local notation "home" => (Stream.Rill.read p,(0:ℝ))

open Dune.Course (Track)
theorem alone (h:Facet p m x):Alone p m x:=fun _ hg hh=>unique_neutral h.toSun h.small h.edge h.flat h.cold hg hh
theorem ride {T:ℝ} (h₀:Stone f (Stream.Rill.Sill.game r d (u,0)) (Stream.Rill.Sill.ctr r d (u,0)) (Stream.Rill.Sill.edge r d (u,0)))
    (h:∀t∈Icc 0 T,Ready r d (u,t)):
    ∀t∈Icc 0 T,Stone f (Stream.Rill.Sill.game r d (u,t)) (Stream.Rill.Sill.ctr r d (u,t)) (Stream.Rill.Sill.edge r d (u,t)):=by
  let g:=fun y=>Stream.Rill.Sill.game r d (u,y)
  let m:=fun y=>Stream.Rill.Sill.ctr r d (u,y)
  let x:=fun y=>Stream.Rill.Sill.edge r d (u,y)
  apply Duets.forever (Q:=fun t=>Stone f (g t) (m t) (x t)) h₀
  · intro t ht hJ
    filter_upwards [((h _ ht).code.prodMk (h _ ht).height).eventually (promote (h _ ht).facet hJ.calm (alone (h _ ht).facet) hJ.localizes)] with s hs hS
    simp only [Shelf.recover] at hs
    exact hs _ (h _ hS).facet
  intro t ht hJ
  have hG:=h t (Ioc_subset_Icc_self ht)
  have hh:∀ᶠs in 𝓝[<] t,Stone f (g s) (m s) (x s):=
    (show ∀ᶠs in 𝓝[<] t,s∈Ioo 0 t from Ioo_mem_nhdsLT ht.1).mono fun _ hs=>hJ _ (Ioo_subset_Ico_self hs)
  have hS:=hG.avoid (hh.frequently.mono (fun _ he=>⟨_,_,he⟩))
  have hn:NearStone f (g t) (x t):=by
    intro hn
    obtain ⟨s,hs,hx⟩:=(hh.and (((hG.code.prodMk hG.height).eventually hn).filter_mono nhdsWithin_le_nhds)).exists
    simp only [Shelf.recover] at hx
    exact hx ⟨_,hs⟩
  exact remains hG.facet hS (alone hG.facet) hn

open Arch.Knit (key put)
open Stream.Rill.Sill (lead game_eq)
theorem startP (h:Facet p m x):
    ∀ᶠz in 𝓝 (pt p x),∀u m,z.1=Stream.Rill.frame p u→ Stone f (Stream.Rill.body p u) m z.2→
      Stone f (Stream.Rill.Sill.game r d (u,0)) (Stream.Rill.Sill.ctr r d (u,0)) (Stream.Rill.Sill.edge r d (u,0)):=by
  filter_upwards [Tidepool.root (f:=f) k h,continuousAt_fst.eventually r.same,continuousAt_fst.eventually (Braid.nearby k h)]
    with z hh hu hv u m he hj
  have h₀:k.value z.1=0:=hh m (by rw [he];exact hj)
  have hl:lead p d (u,0)=Arch.Arc.Loom.route k.value z.1:=by
    rw [Arch.Arc.Loom.route,h₀,he];simp [lead]
  have hr:Stream.Rill.Sill.bend r d (u,0)=z.1:=by rw [Stream.Rill.Sill.bend,hl,hu]
  have ht:Facet (param z.1) (a.mark z.1) (k.turn z.1):=hv h₀
  have hC:¬circuit (model (param z.1)):=by rw [he];exact hj.calm
  have hT:beneath f (param z.1):=by rw [he];exact hj.foot
  rw [game_eq,Stream.Rill.Sill.ctr,Stream.Rill.Sill.edge,hr]
  exact ⟨ht.toGood,ht.small,hC,ht.cold,ht.edge,ht.flat,hT⟩


end Ridge

end Tidepool

end Zephyr
end Chambers.Ascend.Dune
