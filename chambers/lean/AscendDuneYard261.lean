import AscendDuneUnit261
import AscendDuneThreshold261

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

namespace Balance
variable {t:Plane} {β:ℝ}
def tent (t:Plane) := Equal.ceiling (atP t 0)+1
def cap (t:Plane) := unit t (tent t)
def yard (b:Bool) : Set Shelf.Site := {v|∃t∈base b,∃β,Good (atP t β) ∧ unit t β=v}
theorem canopy (h:t∈base b) : Good (atP t (tent t)) := by
  have hp:=sun (β:=0) h
  have ha:=hp.pos
  have hq:=hp.left
  have ht:0<tent t := by unfold tent Equal.ceiling;positivity
  apply (level h ht).good
  apply Equal.high (sun h)
  rw [beta h]
  exact lt_add_one _
theorem cap_reg (h:t∈base b) : ContinuousAt cap t := by
  have hq:=h.1
  have hk:=sub_pos.mpr h.2.1
  have hv:=h.2.2.1
  unfold cap
  dsimp [tent,Equal.ceiling,atP,unit,A,C,Shelf.form,Params.t]
  fun_prop (disch:=positivity)
theorem high (h:t∈base b) (hp:Good (atP t β)) {y:ℝ} (hy:β≤y) : Good (atP t y) := by
  have hx:=hp.away
  rw [beta h] at hx
  apply (level h (hx.trans_le hy)).good
  intro r hr he
  have hw:=(level h hx).sound hp r hr he
  unfold Rock.B at hw ⊢
  rw [beta h] at hw ⊢
  exact (sub_le_sub_left hy _).trans_lt hw

theorem upright (h:t∈base b) (hp:Good (atP t β)) {y:ℝ} (hy:β≤y) :
    JoinedIn (yard b) (unit t β) (unit t y) := by
  have hc:Continuous (unit t) := by unfold unit;fun_prop
  let S:=unit t '' Ici β
  have hs:IsPathConnected S:=((convex_Ici β).isPathConnected ⟨β,mem_Ici.mpr le_rfl⟩).image hc
  exact (hs.joinedIn _ (mem_image_of_mem _ (mem_Ici.mpr le_rfl))
    _ (mem_image_of_mem _ (mem_Ici.mpr hy))).mono (image_subset_iff.mpr fun w hw=>⟨_,h,w,high h hp hw,rfl⟩)
theorem access (h:t∈base b) (hp:Good (atP t β)) : JoinedIn (yard b) (unit t β) (cap t) := by
  rcases le_total β (tent t) with hh|hh
  · exact upright h hp hh
  exact (upright h (canopy h) hh).symm
theorem connected : IsPreconnected (yard b) := by
  rcases (yard b).eq_empty_or_nonempty with he|hv
  · rw [he];exact isPreconnected_empty
  obtain ⟨v,t,h,β,hβ,rfl⟩:=hv
  have hp:ContinuousOn cap (base b):=fun _ ht=>(cap_reg ht).continuousWithinAt
  have hu:cap '' base b ⊆ yard b:=image_subset_iff.mpr (fun _ ht=>⟨_,ht,_,canopy ht,rfl⟩)
  have hn:=(convex.isPathConnected ⟨_,h⟩).image' hp
  have hs:IsPathConnected (yard b) := by
    refine ⟨cap t,hu (mem_image_of_mem _ h),?_⟩
    rintro _ ⟨u,hu',a,ha,rfl⟩
    exact ((hn.joinedIn _ (mem_image_of_mem _ h) _ (mem_image_of_mem _ hu')).mono hu).trans
      (access hu' ha).symm
  exact hs.isConnected.isPreconnected
end Balance
end Chambers.Ascend.Dune
