import CrestOuter261
import LastRows261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open Chambers.Crest.Transfer (proper)
variable {f:Coeff} {b:Bool} {p:Params}
theorem Gate.positiveOblique (h:Gate f b p) (hq:p.q<0):0≤Trident.G p:=by
  obtain ⟨u⟩:=h.fleet
  have hv:u.chart.q<0:=u.here.symm ▸ hq
  exact u.here ▸ u.toParcel.nonnegative hv
theorem upper_peak: HighPeak:=by
  intro p u k hq hc ht J i hj hi a ha
  have h:=u.range
  have hm:u.src∈u.chart.field.good:=FourCycles.enclosed_good k.valid.surrounds k.valid.zero
  have hq':u.chart.q<0:=hq
  have hc':0<u.chart.C:=hc
  obtain ⟨s,hs⟩:=Crest.tip h hc'
  obtain ⟨V⟩:=Crest.Below.twin h hq' hs hm k.valid.pos ht.le hi.1.le
  exact Crest.Transfer.direct (V.up.moves ha h hc' hs hm k.valid.pos hj.2.1 ht.le (fun q=>(freight u).nonnegative q))
theorem upper_first:HighFirst:=by
  intro f b p h hc hg c J i _ _ hj hi a ha
  have he:=h.1
  have hu:=he.toMark
  obtain ⟨s,hs⟩:=Crest.tip hu.toArea hc
  obtain ⟨V⟩:=Crest.Transfer.wind_raw hu hs hi.1.le hg
  exact Crest.Transfer.guided (V.moves ha hu.toArea hc hs (proper hu) hu.toArea.pos hj.2.1 hu.weak.le
    he.positiveOblique) (tangent hu i)
theorem upper_second:HighSecond:=by
  intro f b p h hc _ _ J i hj hi a ha
  have hu:=h.toMark
  obtain ⟨s,hs⟩:=Crest.tip hu.toArea hc
  obtain ⟨V⟩:=Crest.Transfer.both hu hs hi.1.le
  exact (Crest.Transfer.direct (c:=0) (V.up.moves ha hu.toArea hc hs (proper hu) hu.toArea.pos hj.2.1
    hu.weak.le h.positiveOblique)).self_of_nhds
theorem three_connected:Reaches 3:=entire upper_peak upper_first upper_second
end Chambers.Ascend.Basin.Vale
namespace Chambers
open Chambers.Affine
theorem three_nested: bins (-1) equalCounts (3,3)=6:=Ascend.minus_three Ascend.Basin.Vale.three_connected
theorem exact_iff_pairs:ExactCount ↔ bins (-1) equalCounts (1,1)≤14 ∧ bins (-1) equalCounts (2,2)≤14:=by
  rw [exact_iff_last_rows,three_nested];simp
theorem two_rows: B2=149+4*(bins (-1) equalCounts (1,1)+bins (-1) equalCounts (2,2)):=by
  rw [reduced_count,last_sum,three_nested];ring
end Chambers