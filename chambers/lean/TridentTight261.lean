import TridentSafe261
import AscendBasinFirm261
import AscendValeFleet261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Trident
open FourCycles (Params Loop)
open ChamberFlightRadius (euclid)
open ChamberFlightPeriod (offset)
open Ascend.Basin (Area code form Patch Parcel)
variable {p:Params} {m:Plane} {r:ℝ}

open Bautin (model)
theorem Sound.edgeCase (h:Sound p m) (hg:G p=0) (ht:p.field.trace m≤0):¬circuit (model p):=by
  intro hn
  have hc:=h.toArea.negative_C h.dn
  obtain ⟨hf,K,hk,hs⟩:=h.toArea.anchor hc.le (h.toArea.negative_simple h.dn h.mark h.up h.det)
    h.mark h.det h.up hn
  obtain ⟨s⟩:=FourCycles.Oblique.negative_frame h.low h.dn h.theta
  have he:EdgeForm s m:=⟨h,ht,(names s hc).1.symm.trans hg,
    FourCycles.Oblique.ordinate_mark_pos p s.r s.root s.det.ne hf h.up⟩
  exact he.safe hf K hk hs

theorem Sound.limitBound (h:Sound p m) (hg:0≤G p) (ht:p.field.trace m≤0):Bounded p m:=
  hg.eq_or_lt.elim (fun he=>h.noCircuit (h.edgeCase he.symm ht)) h.positive
end Chambers.Trident
namespace Chambers.Ascend.Basin.Vale
theorem negative_tight {p:FourCycles.Params} (hq:p.q<0): Tight p:=by
  intro u he
  have hg:u.chart.q<0:=he.symm ▸ hq
  exact u.capped hg ((u.sound hg).limitBound (u.nonnegative hg) u.tr_le)
theorem index_tight {p:FourCycles.Params} (h:Index p):Tight p:=
  h.ne.lt_or_gt.elim negative_tight positive_tight
end Chambers.Ascend.Basin.Vale