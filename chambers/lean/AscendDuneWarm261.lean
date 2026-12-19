import AscendDuneGulf261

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
variable {c : Params} {z : Plane} {b : Bool}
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
namespace Gulf
open Duets (Cold)
open Fence.Port (go)
variable {t : ℝ} {P : Positive.Profile}

namespace Rail
variable (h : Rail c P)
include h
theorem climb (ht : 0<t) : Warmer c (go c t) ∧ Warmer c.flipped (go c t).flipped := by
  have hu : c.j<c.j-t*c.R c.A := lt_sub_iff_add_lt.mpr (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ht h.front))
  rw [Fence.Port.goes]
  exact ⟨⟨rfl,rfl,rfl,fun _=>add_lt_add_right hu _⟩,
    ⟨rfl,rfl,rfl,fun _=>add_lt_add_right (div_lt_div_of_pos_right hu (sq_pos_of_pos h.pos)) _⟩⟩
theorem calm (hw : Backing 1 true c m z) (ht : t∈Icc 0 1) : ¬circuit (model (go c t)) := by
  rcases ht.1.eq_or_lt with rfl|hh
  · rw [go,Drive.zero];exact fun he=>(regular_iff _).mp hw.live (.inr (.inr (.inr he)))
  obtain ⟨_,hd⟩ := h.stage ht
  intro he
  rcases hd.well.region.circuit_emits hd.pure he with hr|hr
  · exact hw.toGlass.up_clear h.theta hw.rises (h.climb hh).1 hr
  exact hw.back_clear h.theta (h.climb hh).2 hr
theorem cold (hd : Desk (go c t) m) (ht : t<1) : (go c t).field.trace m<0 := by
  have hs := (h.toCold.straight h.sink).alpha ht
  have hr : (go c t).R (go c t).A<0 :=
    neg_pos.mp ((div_pos_iff_of_pos_right (add_pos zero_lt_one hd.pos)).mp hs)
  exact hd.toGood.heat (b:=true) hd.well.upper hd.well.zero hr
theorem end_weak : (go c 1).α=0 := by rw [go,(h.toCold.straight h.sink).alpha_eq,sub_self,zero_mul]
end Rail

theorem continuous (c : Params) : Continuous (fun t=>codeP (go c t)) := by
  simp only [Fence.Port.goes,Shelf.code,Fence.Two.rise,Ascend.height,Ascend.ceiling,Ascend.base,Params.t]
  fun_prop

end Gulf
end Chambers.Ascend.Dune
