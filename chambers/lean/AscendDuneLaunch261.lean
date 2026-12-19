import AscendDuneThaw261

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

variable {r t:ℝ} {e:Bool} {g:ℝ→Shelf.Site}
theorem arrived_left (hst : r<t) (hg : ContinuousAt g t)
    (hs : ∀s∈Ico r t,Arrives n b e f (g s)) : Arrives n b e f (g t) := by
  intro hn
  have hh := hg.eventually (eventually_eventually_nhds.mpr hn)
  obtain ⟨s,hr,hh⟩ := ((show ∀ᶠs in 𝓝[<] t,s∈Ioo r t from Ioo_mem_nhdsLT hst).and
    (hh.filter_mono nhdsWithin_le_nhds)).exists
  exact hs _ (Ioo_subset_Ico_self hr) hh

theorem arrives_end (hst : r<t) (h : Arrives n b e f (g r))
    (hg : ∀s∈Icc r t,ContinuousAt g s)
    (hp : ∀s∈Ico r t, (g s).2.2.2=0 ∧ side e (param (g s)).θ ∧ Sun (param (g s)))
    (hu : ∀s∈Ico r t,Touch n b f (g s) → Sustains n b e (g s)) :
    Arrives n b e f (g t) := by
  apply arrived_left hst (hg t ⟨hst.le,le_rfl⟩)
  intro s hs
  have hi {u} (hv:u∈Icc r s):u∈Ico r t:=⟨hv.1,hv.2.trans_lt hs.2⟩
  apply Duets.forever (Q:=fun u=>Arrives n b e f (g u)) h _ _ s ⟨hs.1,le_rfl⟩
  · intro u hv hh
    have hv := hi hv
    have hx := hh.keep (hp u hv).2.2 (hu _ hv hh.touch)
    filter_upwards [(hg u (Ico_subset_Icc_self hv)).eventually hx] with x hx hv
    exact hx (hp x (hi hv)).1 (hp x (hi hv)).2.1
  intro u hv
  exact arrived_left hv.1 (hg _ (Ico_subset_Icc_self (hi (Ioc_subset_Icc_self hv))))

theorem Rest.level (h:Rest c): (codeP c).2.2.2=0 := by
  change Ascend.height _ _=0
  rw [←height_eq h.range];exact h.flat

namespace Surge
theorem reach (h:Good c) (he:c.α=0) (hc:¬circuit (model c)) (hl:c.θ<0)
    (ha:Touch 1 true f (codeP c)) :
    ∃v,Arrives 1 true true f v ∧ (param v).θ=0 ∧ Moor v := by
  let g := fun t=>codeP (go c t)
  have ho : g 0=codeP c := by simp [g]
  have hx := h.rest he
  have hd : Moor (codeP c) := ha.berth (by simpa) hx.level (by simpa) (by simpa using hl.le)
  have hw (s:ℝ) (hs:s∈Icc 0 (-c.θ)) : Good (param (g s)) ∧ (g s).2.2.2=0 ∧
      ¬circuit (model (param (g s))) ∧ (param (g s)).θ=c.θ+s := by
    simp only [g,Shelf.recover]
    exact ⟨good h he hs.1 hs.2,(rest hx hs.1 hs.2).level,safe h he hd hl hs,heading ..⟩
  have hs : Arrives 1 true true f (g 0) := by
    rw [ho]
    exact ha.arrives (by simpa using h.toSun) (by simpa [side] using hl)
  have ht:0< -c.θ:=neg_pos.mpr hl
  have ho : Arrives 1 true true f (g (-c.θ)) := by
    apply arrives_end ht hs (fun _ _=>(route h.toSun).continuousAt)
    · intro s hs
      obtain ⟨hd,h₀,_,h₁⟩ := hw s (Ico_subset_Icc_self hs)
      exact ⟨h₀,by change (param (g s)).θ<0;linarith only [hs.2,h₁],hd.toSun⟩
    intro s hs hv
    obtain ⟨hd,h₀,hc,h₁⟩ := hw s (Ico_subset_Icc_self hs)
    exact (hv.berth hd h₀ hc (by linarith only [hs.2,h₁])).sustains
  obtain ⟨hd,h₀,hc,h₁⟩ := hw (-c.θ) ⟨ht.le,le_rfl⟩
  rw [add_neg_cancel] at h₁
  exact ⟨_,ho,h₁,ho.touch.berth hd h₀ hc h₁.le⟩
end Surge
end Chambers.Ascend.Dune
