import AscendBasinWedge261
import AscendBasinParcel261

/-! Existence of a compact minimum with freely varying
positive mixed coefficient. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles (Params)
open Bautin (model)
variable {p r : Params} {m : Plane}

def basin (p : Params) : Set Patch := {z | Wedge p (form z)}
def upperJ (p : Params) := (1+p.q)*p.t^2+|footing p| * p.A
def container (p : Params) : Set Patch :=
    ({p.q} ×ˢ Icc (depth p) p.C) ×ˢ Icc 2 p.A ×ˢ Icc (footing p) 0 ×ˢ Icc 0 (upperJ p)
theorem compact_container (p : Params) : IsCompact (container p) :=
  (isCompact_singleton.prod isCompact_Icc).prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))

theorem Wedge.contains (h : Wedge p r) (hq : 0<p.q) (hc : 0<p.C) : code r∈container p := by
  obtain ⟨hu,ha,m,ht,⟨t⟩⟩ := h.won
  have hi : 0<r.q := h.index.symm ▸ hq
  have hv := ha.top_all hi t.mid ht (slopes t hu ht).2.1.le
  have hs := ha.bias_pos hi hv.le
  have he : r.e≤0 := by linarith only [ha.force_end,mul_pos (h.force hc) ha.pos]
  refine ⟨⟨h.index,h.floor_C hc,h.high⟩,⟨ha.large.le,h.bound⟩,⟨h.bottom,he⟩,hs.le,?_⟩
  have hw := ha.R_A
  rw [r.R_at_A ha.pos.ne' ha.bank.ne',show r.t=p.t by rw [Params.t,h.index];rfl,h.index] at hw
  change r.j≤upperJ p
  unfold upperJ
  linarith only [hw,mul_le_mul_of_nonneg_right ((neg_abs_le _).trans h.bottom) ha.pos.le,
    mul_le_mul_of_nonneg_left h.bound (abs_nonneg (footing p)),mul_nonneg (h.force hc).le (sq_nonneg r.A)]

theorem closure_contained (hq : 0<p.q) (hc : 0<p.C) : closure (basin p)⊆container p :=
  closure_minimal (fun z h => Wedge.contains (r:=form z) h hq hc) (compact_container p).isClosed

theorem container_index (h : Win p) (hq : 0<p.q) (hc : 0<p.C)
    (hr : code r∈container p) : Index r := by
  have hk := h.2.1
  have hv : r.q=p.q := hr.1.1
  have ha : 1<p.A := by linarith only [hk.large]
  have he : 0<r.C := (depth_pos ha hc).trans_le hr.1.2.1
  refine ⟨hv.symm ▸ hk.low,hv.symm ▸ hk.high,hv.symm ▸ hq.ne',he.ne',?_⟩
  unfold Params.θ Params.k
  rw [hv]
  have := sub_pos.mpr hk.right
  positivity

theorem bottom_peak (h : Win p) (hq : 0<p.q) (hc : 0<p.C) :
    ∃ x∈closure (basin p),∀ u∈basin p,x.2.1≤u.2.1 := by
  have ht := (compact_container p).of_isClosed_subset isClosed_closure (closure_contained hq hc)
  obtain ⟨x,hx,hl⟩ := ht.exists_isMinOn ⟨code p,subset_closure (Wedge.same h)⟩
    (continuous_snd.fst.continuousOn)
  exact ⟨x,hx,fun u hu => hl (subset_closure hu)⟩

end Chambers.Ascend.Basin