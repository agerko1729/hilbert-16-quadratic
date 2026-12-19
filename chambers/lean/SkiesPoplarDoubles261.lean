import SkiesPoplarBasis261
import SkiesHavenBasis261

/-! Four finite zeros of positive leading degree and three real directions. 
All chambers with two cycles in a single nest have at most three
representatives after fixing its orientation and stability. -/
open Set
noncomputable section
namespace Chambers.Skies.Median
open Trine Coast
theorem Coast.Gust.source_basis {w:Data} (h:Backing 2 1 w):Coast.Gust.Basis 1 w.f:=by
  rcases Coast.Gust.source_bay h with he|he
  · exact he
  obtain ⟨v,p,m,b,y,hv,hp⟩:=Haven.Sycamore.opening h he
  exact Haven.Poplar.basis hp hv
theorem Coast.Gust.source_connected:Bridges (Backing 2 1):=fun _ _ hw hz=>
  (Coast.Gust.source_basis hw).join (Coast.Gust.source_basis hz)
theorem doubles:Last.tally 2 3 1≤3:=doubles_bound Coast.Gust.source_connected Coast.Gust.sink_connected
end Chambers.Skies.Median