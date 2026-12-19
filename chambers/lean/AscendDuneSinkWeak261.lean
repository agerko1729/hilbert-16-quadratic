import AscendDuneTouch261
import AscendDuneHard261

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

theorem Desk.shift (h : Desk c m) (s : Cold c P) (ht : c.field.trace m<0) : P.d<0 := by
  apply lt_of_le_of_ne s.shift
  intro e
  have he : c.R c.A=0 := by rw [(Fence.Two.levels s.repr).1,e,mul_zero,zero_mul]
  have hg := h.well.unique_R h.pos he
  rw [Params.mark_trace h.range h.well.upper h.well.zero,Params.h,←hg,sub_self,zero_mul,zero_div] at ht
  exact ht.false

theorem Desk.valid (h : Desk c m) (ht : c.field.trace m<0) (hc : ¬circuit (model c))
    (he : Cross c m x) (hr : deriv (Δ c m) x≠0) : model c∈U := by
  obtain ⟨P,s⟩ := h.shape
  refine h.toGood.regular h.well.upper h.well.zero ht.ne hc ?_ (fun _ _=>s.back)
  intro y hy
  rcases lt_trichotomy x y with hv|rfl|hv
  · rw [Duets.D,delta_eq hy.ray hy.zero,sub_ne_zero]
    exact (ChamberInputs.DriveTest.simple_pair s.repr (h.shift s ht) he hy hv).2
  · exact hr
  rw [Duets.D,delta_eq hy.ray hy.zero,sub_ne_zero]
  exact (ChamberInputs.DriveTest.simple_pair s.repr (h.shift s ht) hy he hv).1

theorem Desk.stable (h : Desk (param v) m) (ht : (param v).field.trace m<0)
    (hc : ¬circuit (model (param v))) (hh : Touch 1 true f v) : Rig 1 true (param v) := by
  obtain ⟨P,s⟩ := h.shape
  obtain ⟨u⟩ := h.toGood.tide h.well.upper h.well.zero hh.rig
  obtain ⟨a,ha,hv⟩ := u.positive h.toGood hc h.well.upper h.well.zero ht.ne
    (opposite_neutral s.repr (h.shift s ht))
  exact h.toGood.known h.well.upper h.well.zero hh.rig (h.valid ht hc ha hv.ne') ht

theorem weak (h : Backing 1 true c m z) (ht : c.θ<0) :
    ∃v:Shelf.Site,Desk (param v) (vertex (param v)) ∧ (param v).α=0 ∧
     ¬circuit (model (param v)) ∧ Touch 1 true (model c) v := by
  obtain ⟨P,hp⟩ := start h (by decide) ht
  let g (t:ℝ) := codeP (go c t)
  have he (t : ℝ) : param (g t)=go c t := Shelf.recover _
  have hs : Stays 1 true (model c) (param (g 0)) := by
    rw [he,go,Drive.zero]
    exact ⟨⟨_,_,h⟩,Access.from_join (.refl h.live)⟩
  have hv : Touch 1 true (model c) (g 1) := by
    apply touch_end zero_lt_one hs (fun _ _=>(continuous c).continuousAt)
    intro t h₁ hu
    have hw := Ioo_subset_Icc_self h₁
    obtain ⟨r,hr⟩ := hp.stage hw
    have hz := hp.cold hr h₁.2
    have hc := hp.calm h hw
    rw [←he] at hr hz hc
    exact hr.stable hz hc hu
  refine ⟨g 1,?_⟩
  have h₁ : (1:ℝ)∈Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  obtain ⟨r,hr⟩ := hp.stage h₁
  have hz := hp.end_weak
  have hu := hr.well.unique _ hr.pos (hr.toGood.rest hz).zero
  rw [he]
  exact ⟨hu.symm ▸ hr,hz,hp.calm h h₁,hv⟩
end Gulf
end Chambers.Ascend.Dune
