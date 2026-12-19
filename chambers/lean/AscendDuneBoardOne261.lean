import AscendDunePort261
import AscendDuneRange261
import AscendDuneRecede261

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
open Duets (Limits Free Stem)
variable {R : ℝ}

theorem Board.live (h:Board c m R) (ht:0<c.field.trace m) (hh:0<c.θ) : model c∈U :=by
  have hf:=h.toGood.finite h.upper h.zero ht.ne'
  obtain ⟨L,hL,hp⟩:=h.left_test ht
  have hs:=h.toStill.forced h.top (h.stem.part hL.1) hL.2 hp h.negD
  have hu:= (h.toStill.alone_near h.top).self_of_nhds ((evalu ..).symm.trans h.zero)
  have hc:Tests.Clean (field (model c)) m:=(Stream.stable h.toGood hh h.zero h.upper ht).1
    (hs.robust hf h.toSun.infinity h.safe hu)
  exact (regular_iff _).mpr (not_or.mpr ⟨hf,not_or.mpr ⟨h.toSun.infinity,not_or.mpr ⟨hc.no_neutral hu,h.safe⟩⟩⟩)
theorem Board.no_climbs (h:Board c m R) : ¬Climbs c m := by
  rintro ⟨y,hy,hc⟩
  have hs:=h.stem.part hy.ray.pos
  obtain ⟨t,ht,h₀,h₁⟩ := find_cross false (f:=Δ c m) (h.free _ hy)
    (fun t ht=>((hs t ht).regular h.zero).1.sub analyticAt_id) ⟨(sub_eq_zero.mpr hy.fix).ge,h.negD.le⟩
  exact (hc t ht.1 ⟨h.zero,h.upper,hs _ ht,sub_eq_zero.mp h₀⟩).not_ge h₁

theorem Board.rig (h:Board c m R) (ht:0<c.field.trace m) (hh:0<c.θ) : Rig 1 false c :=by
  obtain ⟨z,hz,he⟩ := h.rear
  have hv (n:ℕ) (hn:(c.field.nest m).encard=n) : Backing n false c m z :=by
    refine ⟨⟨h.toSun,h.live ht hh,h.pure,h.upper,h.zero,hz,he,?_⟩,ht,h.toGood.back he hz⟩
    unfold sizes
    rw [model_field,h.top.only h.toGood h.upper h.zero,hn]
  obtain ⟨x,hx⟩:=h.cross ht
  have hl:1≤(c.field.nest m).encard:=one_le_encard_iff_nonempty.mpr ⟨_,strong_orbit hx.periodic hx.zero (horiz c) ht.ne' hx.surrounds⟩
  have h₂:(c.field.nest m).encard≤2:=by
    apply (ENat.lt_add_one_iff (by simp : (2:ℕ∞) ≠ ⊤)).mp
    exact lt_of_not_ge (Stream.stable h.toGood hh h.zero h.upper ht).2
  rcases h₂.eq_or_lt with h₂|h₂
  · exact (h.no_climbs (hv 2 h₂).rises₂).elim
  exact ⟨m,z,hv 1 (le_antisymm ((ENat.lt_add_one_iff (by simp : (1:ℕ∞) ≠ ⊤)).mp h₂) hl)⟩

end Chambers.Ascend.Dune
