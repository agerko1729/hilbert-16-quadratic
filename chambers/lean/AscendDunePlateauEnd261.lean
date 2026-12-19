import AscendDunePlateauDrag261
import AscendDunePlateauHealthy261
import AscendDuneSillSpring261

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


namespace Plateau
open Arch.Arc
variable {p:Params} {a b t s:ℝ}
local notation "idx" => FourCycles.One.index

open Braid (bud)
open Stream.Rill.Sill (Spring)
theorem arrives_tie (h:Head p) (w:Good p) (hJ:bud f p 0):bud f (point p (idx p)) 0:=by
  let S:=Icc p.A (idx p)
  let Z:={t∈S|bud f (point p t) 0}
  have hc:IsClosed Z:=by
    apply isOpen_compl_iff.mp
    rw [isOpen_iff_mem_nhds]
    intro t ht
    by_cases ha:t∈S
    · have hp:¬bud f (point p t) 0:=fun he=>ht ⟨ha,he⟩
      have hu:ContinuousAt (fun x=>Stream.Rill.pt (point p x) 0) t:=by
        simp only [Stream.Rill.pt,site_record];exact (h.steady ha.1).prodMk continuousAt_const
      filter_upwards [hu.eventually_mem (isClosed_closure.isOpen_compl.mem_nhds hp)] with s hs he
      exact hs he.2
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ha] with s hs he
    exact hs he.1
  have hn:Z.Nonempty:=by
    refine ⟨p.A,⟨le_rfl,h.length⟩,?_⟩
    rw [point,h.site_same w,Shelf.recover];exact hJ
  have he:IsCompact Z:=isCompact_Icc.of_isClosed_subset hc (fun _ he=>he.1)
  obtain ⟨a,⟨ha,hw⟩,hm⟩:=he.exists_isGreatest hn
  rcases ha.2.eq_or_lt with rfl|hx
  ·exact hw
  obtain ⟨j⟩:=platform (h.path ha) (h.healthy w _ ha) (h.strict ⟨ha.1,hx⟩)
  obtain ⟨t,ht,hb⟩:=j.goes h ⟨ha.1,hx⟩ hw
  exact (ht.1.not_ge (hm ⟨⟨ha.1.trans ht.1.le,ht.2.le⟩,hb⟩)).elim
theorem landed (h:Stream.Rill.Sill.Spring f):Arch.Twig.Tie.Home true f:=by
  obtain ⟨p,j,hj⟩:=h
  let k:=head j
  exact ⟨_,k.eligible (k.healthy j.toGood _ ⟨k.length,le_rfl⟩),(arrives_tie k j.toGood hj).touch⟩
theorem ordered:Ordered 2 true false:=Stream.Rill.Sill.spring_sufficient fun _ h=>landed h
end Plateau

end Chambers.Ascend.Dune
