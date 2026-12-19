import AscendDuneInner261
import AscendDuneWeakHeight261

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

theorem Desk.neutral (h : Desk c m) (hz : c.α=0) : FourCycles.One.Stable.Neutral c := by
  obtain ⟨P,hp⟩ := h.shape
  have he := (Fence.Two.levels hp.repr).1
  rw [(h.toGood.rest hz).flat,eq_comm,mul_eq_zero] at he
  exact ChamberInputs.joined_neutral hp.repr
    ((mul_eq_zero.mp (he.resolve_right (add_pos h.pos P.S_pos).ne')).resolve_left P.u_pos.ne')

theorem hard (h : Desk (param v) (vertex (param v))) (he : (param v).α=0)
    (hs : UpEnd (param v) (vertex (param v)) x) : Hard (param v) (vertex (param v)) := by
  have hz := h.neutral he
  have hv : v.2.2.2=0 := by rw [←Shelf.height_form,←height_eq h.range];exact (h.toGood.rest he).flat
  intro y hy
  rcases le_or_gt x y with ht|ht
  · exact (hs.pos hz ht hy).ne'
  obtain ⟨hx,hd⟩ := hs.1.resolve_left (hy.ray.pos.trans ht).ne'
  exact no_inner h.toGood hv h.well.region.theta hy hx ht hd hz

structure Dry (c : Params) : Prop extends Desk c (vertex c) where
  level : c.α=0
  simple : Hopf.SimpleMark (model c) (vertex c)
  x : ∃x,UpEnd c (vertex c) x

theorem dry (h : Desk (param v) (vertex (param v))) (he : (param v).α=0)
    (hc : ¬circuit (model (param v))) (hs : Touch 1 true f v) : Dry (param v) := by
  have ht := h.toGood.rest he
  obtain ⟨a⟩ := h.toGood.tide h.well.upper h.well.zero hs.rig
  obtain ⟨x,hx⟩ := a.witness h.toGood ht.zero ht.weak h.well.upper hc (h.neutral he)
  exact ⟨h,he,h.toGood.simple he hc (hard h he hx) (fun _ _=>h.shape.choose_spec.back),x,hx⟩
end Gulf

theorem Touch.size (hs : Touch n b f v) (h : Good (param v)) (hy : 0<m.2)
    (hh : Hopf.SimpleMark (model (param v)) m) :
    (param v).field.cycles=(param v).field.nest m ∧ ((param v).field.nest m).encard≤n := by
  obtain ⟨u⟩ := h.tide hy ((evalu ..).trans hh.zero) hs.rig
  have hd := ((Shelf.works h.left).prodMk u.analytic.continuousAt).tendsto.comp u.curve
  rw [u.origin] at hd
  obtain ⟨_,_,hm⟩ := Hopf.nest_more hh.hyperbolic m
  obtain ⟨i,hi,hj⟩ := (hd.eventually (hh.rest.and hm)).exists
  obtain ⟨z,hz⟩ := u.places i
  have h₀ := (evalu ..).symm.trans hz.zero
  have hk := hi h₀
  have hn := le_self_add.trans (hj h₀)
  simp only [Function.comp_apply,model_field,hz.toGlass.only] at hk hn
  rw [hz.toGlass.nest] at hn
  refine ⟨?_,hn⟩
  symm
  apply Set.eq_of_subset_of_ncard_le (fun _ ht=>ht.1) _ (by
    rw [←model_field];exact cycles_finite _)
  omega
end Chambers.Ascend.Dune
