import AscendDuneCaught261
import AscendDuneHeat261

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

open Bautin.Sky (Lee res)
variable {d:Params}
namespace Heat
variable (h : Heat d c)
include h
def lee (w : Sun c) (u : Flight d) : Lee c := by
  have hk:d.k=c.k := by unfold Params.k;rw [h.q]
  have hs := (u.north.shape (sub_pos.mpr u.good.upper) u.good.endneg).2.2.1
  refine ⟨w,Bautin.Sky.slope u.b,hk ▸ hs,u.tangent,u.ratioTerm,u.tangent_rate,u.tangent_bound,u.ratio_bound,
    u.end_high,u.ratioTerm_high,?_⟩
  intro y hy
  have hz : u.ratioTerm y*Flight.run d (u.tangent y) y=res d (u.tangent y) y := div_mul_cancel₀ _ (u.run_pos hy).ne'
  rw [←h.run,hz]
  exact h.press _ hy
theorem cuts (w : Bay c m) (u : Flight d) : 0<w.lip (h.lee w.region u) := by
  apply (w.lip_at _ 0).mp
  rw [show launch m 0=m by simp [launch]]
  refine ⟨w.upper,?_⟩
  rw [Lee.span_run,←evalu,w.zero,Prod.snd_zero,sub_zero,←h.run]
  exact u.run_pos w.upper

end Heat
theorem Glass.cool (h : Glass n c m z) (hg : Descends c m)
    (hh : Heat d c) : ¬Nonempty (Flight d) := by
  rintro ⟨v⟩
  let w := h.toSun.bay h.pure h.up h.zero
  have hfin := Limit.simple_finite_fixed (fun a ha => (h.pure a ha).ne') h.toSun.infinity
  exact no_lee w hfin hg (hh.lee w.region v) (hh.cuts w v)

end Chambers.Ascend.Dune
