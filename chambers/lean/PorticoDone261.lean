import PorticoNudge261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Hill
theorem resolve {u:Data} (h:Crest f u) (ho:Solo f):Known f:=by
  by_contra hn
  let G:=box u∩closure {w|Cleared f w}
  have hc:IsCompact G:=(compact_box h.1).inter_right isClosed_closure
  obtain ⟨v,hv,hg,_⟩:=nudge h.1 h (arrive h.1) ho hn
  have he:G.Nonempty:=⟨v,hv,subset_closure hg⟩
  obtain ⟨z,hz,ht⟩:=hc.exists_isMinOn he smooth_heat.continuous.continuousOn
  have hv:=limit (included h.1 hz.1) ho hn (mem_closure_iff_frequently.mp hz.2)
  obtain ⟨w,hw,hc,hh⟩:=nudge h.1 hv hz.1 ho hn
  exact hh.not_ge (ht (show w∈G from ⟨hw,subset_closure hc⟩))
end Hill
theorem Tie.known (h:Tie f) (ho:Solo f):Known f:=by
  obtain ⟨u,hu,hb,he⟩:=h.tower
  exact Hill.resolve ⟨hu,he,Hill.clear hu hb⟩ ho
theorem arrive {a:Last.Row} (ha:a∈Last.sector 1 1 3):Known a.val:=
  (port ha).elim id (fun h=>h.known (solo_sector ha))
theorem join {a b:Last.Row} (ha:a∈Last.sector 1 1 3) (hb:b∈Last.sector 1 1 3):JoinedIn U a.val b.val:=
  Data.visit_unique (arrive ha) (arrive hb)
theorem upper:Last.tally 1 1 3≤1:=by
  apply Set.encard_le_one_iff_subsingleton.mpr
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  exact Sct.row_component (join ha hb)
end Chambers.Portico
