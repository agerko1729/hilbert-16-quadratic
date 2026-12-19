import AscendDuneGladeCount261
import DuneFirEnd261
import ZgladeEnd261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}


namespace Glade
theorem unique_height (f g:Coeff) (h:Height f) (k:Height g):Visit f g:=by
  obtain ⟨p,h,hh⟩:=h
  obtain ⟨q,k,kh⟩:=k
  obtain ⟨_,h,ha,hc,hu⟩:=safe_summit h hh
  obtain ⟨_,k,ka,kc,ku⟩:=safe_summit k kh
  exact unified h k ha ka hc kc hu ku
theorem ordered:Ordered 2 true true:=fun _ _ hp hq ha hb=>unique_height _ _ (arrived hp ha) (arrived hq hb)
end Glade

/-- In the three-direction, leading degree +2 chart with no finite saddle, the
normalized row with two cycles in a single nest contributes at most two chambers. -/
theorem double:Last.tally 2 2 0≤2:=Glade.sufficient Glade.unique_height

end Chambers.Ascend.Dune
