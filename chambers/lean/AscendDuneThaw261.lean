import AscendDuneGlacier261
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

open Bautin.Sky in
theorem Sun.emits (w : Sun c) (hf : Pure (model c)) (hc : circuit (model c)) :
    Nonempty (Flight c) ∨ Nonempty (Flight c.flipped) := by
  have hu := w.upper hf
  have hu' := hu.mirror w.range hf
  obtain ⟨N⟩ := network_of_circuit hc
  obtain ⟨v,hv⟩ := N.inhabit
  have he := hf.boundary (N.isSaddle hv)
  obtain ⟨M,hM⟩ := Bautin.Sky.mirrored w.range hv he
  rcases lt_trichotomy v.1.2 0 with hl|hl|hl
  · exact .inr (hu'.flight (hu'.west_of_north hM ⟨by simp [he],neg_pos.mpr hl,M.isSaddle hM⟩))
  · rcases yaxis v (N.isSaddle hv).1 he hl with rfl|rfl
    · exact .inl (hu.flight hv)
    exact .inr (hu'.flight (N:=M) (by simpa [Bautin.Sky.east,Bautin.Sky.west] using hM))
  exact .inl (hu.flight (hu.west_of_north hv ⟨he,hl,N.isSaddle hv⟩))

def cool (c:Params) (d:ℝ) : Params := {c with j:=c.j+d}
@[simp] theorem cool_start (c:Params):cool c 0=c := by simp [cool]
theorem cool_reg (c:Params):Tendsto (fun t=>codeP (cool c t)) (𝓝 0) (𝓝 (codeP c)) := by
  have hu:Continuous (fun t=>codeP (cool c t)) := by
    dsimp [Shelf.code,cool,Ascend.height,base,Ascend.ceiling,Params.t];fun_prop
  simpa only [cool_start] using hu.tendsto 0
theorem Rest.cool_height (h:Rest c) (t:ℝ) : (codeP (cool c t)).2.2.2=t := by
  change c.j+t-Ascend.ceiling c c.A c.e=t
  rw [h.ceiling];ring
theorem Sustains.signed {e:Bool} (h:Sustains n b e (codeP c)) (hr:Rest c) (ht:side e c.θ) :
    ∃d,side b d ∧ Rig n b (cool c d) := by
  obtain ⟨d,hd,hs⟩ := ((Sheet.sign_freq b).and_eventually ((cool_reg c).eventually h)).exists
  have hu : codeP (cool c d)∈cell b e := ⟨by rwa [hr.cool_height],by rwa [Shelf.recover]⟩
  exact ⟨d,hd,by simpa only [Shelf.recover] using hs hu⟩

namespace Surge
variable {t d:ℝ}
theorem heats (h:Sun c) (hd:d<0) (ht:0≤t) :
    Heat (cool c d) (go c t) ∧ Heat (cool c d).flipped (go c t).flipped := by
  refine ⟨⟨rfl,rfl,?_⟩,⟨rfl,rfl,?_⟩⟩
  · intro y _
    dsimp [go,cool];linarith only [hd,mul_nonneg ht (sq_nonneg (y-c.A))]
  intro y _
  have ha:=h.pos
  dsimp [Params.flipped,go,cool]
  field_simp
  linarith only [hd,mul_nonneg ht (sq_nonneg (c.A*(y+1)))]

theorem safe (h:Good c) (he:c.α=0) (hm:Moor (codeP c)) (hl:c.θ<0) (ht:t∈Icc 0 (-c.θ)) :
    ¬circuit (model (go c t)) := by
  have hs:=good h he ht.1 ht.2
  obtain ⟨a,ha,m,z,hw⟩ := hm.sustains.signed (h.rest he) hl
  obtain ⟨hr,hb⟩ := heats h.toSun ha ht.1
  intro hg
  exact (hs.toSun.emits hs.pure hg).elim (hw.toGlass.heat_up hl hw.rises hr) (hw.heat_back hl hb)
end Surge

end Chambers.Ascend.Dune
