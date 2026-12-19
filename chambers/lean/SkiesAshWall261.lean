import SkiesAshTravel261
import SkiesAshLater261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Ash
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

open Coast
theorem opened (h:Meets f):Gust.Basis 1 f:=by
  obtain ⟨v,p,h,he,hg⟩:=March.travel h
  exact reached h he hg
theorem wall (h:Sap v p) (hg:Nurse f p):Gust.Basis 1 f:=by
  rcases h.angle with he|he
  · exact reached h he hg
  exact opened (lower h he hg)
theorem touch (h:Bank p) (hv:Proper v p) (he:Bright p) (hf:Larch.Floats p)
    (hg:0≤grade p) (hc:¬circuit (v.rf p)) (hn:Nurse f p):Gust.Basis 1 f:=by
  rcases (show Graft v p from ⟨h,hv,he,hc⟩).grows hf hg with hk|hk
  · exact wall hk hn
  exact opened ⟨_,_,hk,hn⟩
end Chambers.Skies.Median.Haven.Ash