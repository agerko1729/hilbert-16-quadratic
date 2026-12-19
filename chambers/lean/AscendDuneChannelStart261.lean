import AscendDuneChannelBase261
import AscendDuneChannelBay261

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

namespace Channel
open Dune.Stream (lo hi)
open Bautin.Sky (Mismatch)
variable {t:ℝ}

open Surge (go)
theorem heats (h:Sun c) (ht:0<t) (hx:x<t*c.A^2) :
    Heat (cool c x).flipped (go c t).flipped:=by
  refine ⟨rfl,rfl,?_⟩
  intro y hy
  have ha:=h.pos
  dsimp [Params.flipped,go,cool]
  field_simp
  linarith only [hx,show 0≤t*c.A^2*(y^2+2*y) by positivity]
theorem safe (h:Good c) (he:c.α=0) (hl:c.θ<0) (ha:Base c) (hm:Nurture 1 false (codeP c))
    (ht:t∈Ioc 0 (-c.θ)) : ¬circuit (model (go c t)):=by
  have hu:=Surge.good h he ht.1.le ht.2
  have hr:=Surge.rest (h.rest he) ht.1.le ht.2
  have hh:Base (go c t):=⟨ha.low,ha.under⟩
  have hv:(go c t).θ≤0:=by rw [Surge.heading];linarith only [ht.2]
  intro hn
  rcases hu.toSun.emits hu.pure hn with hf|hf
  · obtain ⟨v⟩:=hf
    exact Wing.impossible v hu.toSun.range (weak_miss hu.toSun hv hr.pole hu.away hh.holds)
  obtain ⟨d,hd,m,z,k⟩:=hot hm (h.rest he) (mul_pos ht.1 (sq_pos_of_pos h.pos))
  exact k.heat_back hl (heats h.toSun ht.1 hd.2) hf
theorem reach (h:Good c) (he:c.α=0) (hc:¬circuit (model c)) (hl:c.θ<0) (ha:Base c)
    (hp:Touch 1 false f (codeP c)) : Balance.Home false f:=by
  let g:=fun t=>codeP (go c t)
  have ho:g 0=codeP c:=by simp [g]
  have hr:=h.rest he
  have hd:Nurture 1 false (codeP c):=nurture (by simpa) hp hr.level (by simpa using hl.le) (by simpa) (by simpa)
  have hw (s:ℝ) (hs:s∈Icc 0 (-c.θ)) : Good (param (g s)) ∧ (g s).2.2.2=0 ∧
      ¬circuit (model (param (g s))) ∧ (param (g s)).θ=c.θ+s ∧ Base (param (g s)):=by
    simp only [g,Shelf.recover]
    refine ⟨Surge.good h he hs.1 hs.2,(Surge.rest hr hs.1 hs.2).level,?_,Surge.heading ..,ha.low,ha.under⟩
    rcases hs.1.eq_or_lt with rfl|hh
    · simpa using hc
    exact safe h he hl ha hd ⟨hh,hs.2⟩
  have hs:Arrives 1 false true f (g 0):=by
    rw [ho]
    exact hp.arrives (by simpa using h.toSun) (by simpa [side] using hl)
  have ht:=neg_pos.mpr hl
  have hu:Arrives 1 false true f (g (-c.θ)):=by
    apply arrives_end ht hs (fun _ _=>(Surge.route h.toSun).continuousAt)
    · intro s hs
      obtain ⟨hg,hv,_,he,_⟩:=hw _ (Ico_subset_Icc_self hs)
      refine ⟨hv,?_,hg.toSun⟩
      rw [he];change c.θ+s<0;linarith only [hs.2]
    intro s hs hh
    obtain ⟨hg,hv,hc,he,ha⟩:=hw _ (Ico_subset_Icc_self hs)
    exact (nurture hg hh hv (by linarith only [he,hs.2]) hc ha).mono fun _ h hv=>h hv.1
  obtain ⟨hg,hv,_,he,ha⟩:=hw _ ⟨ht.le,le_rfl⟩
  apply Balance.home hu.touch hg hv (by linarith only [he]) ha.holds.1
  simpa [sign] using sub_neg.mpr ha.under
end Channel

end Chambers.Ascend.Dune
