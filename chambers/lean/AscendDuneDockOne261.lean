import AscendDuneDock261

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

theorem Dock.positive (h : Dock c m R) (ht : c.field.trace m<0) (hh : c.θ<0)
    (hr : Cross c m x) : 0<deriv (Δ c m) x := by
  have hx : m∈c.field.marks := ⟨_,strong_orbit hr.periodic hr.zero (horiz c) ht.ne hr.surrounds⟩
  obtain ⟨⟨P,hP,hd⟩,hn⟩ := ChamberInputs.larger_sink_curvature h.pos h.left h.k_pos hh h.away.le h.upper ht hx
  by_contra! hg
  have ha := (hr.ray.regular hr.zero).1
  have h₂ := gap_derivs ha
  change deriv (Δ c m) x=_ ∧ deriv (deriv (Δ c m)) x=_ at h₂
  have hv : ∀ᶠ y in 𝓝[>] x,Δ c m y<0 :=
    FourCycles.DoubleParams.Deformation.right_negative (ha.sub analyticAt_id)
      (sub_eq_zero.mpr hr.fix) hg (fun hz=>h₂.2.trans_lt (hn _ _ hr (sub_eq_zero.mp (h₂.1.symm.trans hz))))
  obtain ⟨y,hy,hy'⟩ := (hv.and (Ioo_mem_nhdsGT (h.free _ hr))).exists
  have hy₀ := hr.ray.pos.trans hy'.1
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc hy'.2.le (Duets.span_cont h.zero (h.stem.part hy₀)) ⟨hy.le,h.posD.le⟩
  have hu' : Cross c m u := ⟨h.zero,h.upper,h.stem _ ⟨hy₀.trans_le hu.1,hu.2⟩,sub_eq_zero.mp he⟩
  have hxu := hy'.1.trans_le hu.1
  have hk : deriv (Δ c m) x≠0 := by
    rw [Duets.D,delta_eq hr.ray hr.zero,sub_ne_zero]
    exact (ChamberInputs.DriveTest.simple_pair hP hd hr hu' hxu).1
  obtain ⟨t,ht',he,h₁⟩ := sink_up hr ht
  have hl : t<x := ht'.lt_of_ne (fun hh=>(hg.lt_of_ne hk).not_ge (hh ▸ h₁))
  exact ChamberInputs.DriveTest.no_three hP hd ⟨h.good,ht⟩ he hr hu' hl hxu

theorem Dock.count (h : Dock c m R) (ht : c.field.trace m<0) (hh : c.θ<0) :
    (c.field.nest m).encard=1 := by
  have hl {x y : ℝ} (hx : Cross c m x) (hy : Cross c m y) : ¬x<y := by
    intro he
    have hg (t) (hv : t∈Icc x y) := h.stem _ ⟨hx.ray.pos.trans_le hv.1,hv.2.trans (h.free y hy).le⟩
    obtain ⟨t,ht',hv,hs⟩ := find_cross false (f:=Δ c m) he
      (fun t he=>((hg t he).regular h.zero).1.sub analyticAt_id)
      ⟨(sub_eq_zero.mpr hx.fix).ge,(sub_eq_zero.mpr hy.fix).le⟩
    exact (h.positive ht hh ⟨h.zero,h.upper,hg _ ht',sub_eq_zero.mp hv⟩).not_ge hs
  apply le_antisymm
  · apply (nest_hits c m).trans (encard_le_one_iff_subsingleton.mpr ?_)
    intro x hx y hy
    let X : Cross c m x := ⟨h.zero,h.upper,hx.1,sub_eq_zero.mp hx.2⟩
    let Y : Cross c m y := ⟨h.zero,h.upper,hy.1,sub_eq_zero.mp hy.2⟩
    exact le_antisymm (le_of_not_gt (hl Y X)) (le_of_not_gt (hl X Y))
  obtain ⟨x,hx⟩ := h.cross ht
  exact one_le_encard_iff_nonempty.mpr ⟨_,strong_orbit hx.periodic hx.zero (horiz c) ht.ne hx.surrounds⟩

theorem Dock.rig (h : Dock c m R) (ht : c.field.trace m<0) (hh : c.θ<0) : Rig 1 true c := by
  have hu := h.toGood.regular h.upper h.zero ht.ne h.safe (fun _ hx=>(h.positive ht hh hx).ne') h.top.lower
  have hv : sizes (model c) m=twins 1 := by
    unfold sizes
    rw [model_field,h.top.only h.toGood h.upper h.zero,h.count ht hh]
    rfl
  obtain ⟨z,hz,he⟩ := h.rear
  exact ⟨m,z,⟨⟨h.toSun,hu,h.pure,h.upper,h.zero,hz,he,hv⟩,ht,h.toGood.back he hz⟩⟩

end Chambers.Ascend.Dune
