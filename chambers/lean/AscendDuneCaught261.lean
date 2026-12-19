import AscendDuneSlipway261
import AscendDunePier261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

namespace Inlet
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin (model)
open Bautin.Sky (Lee Flight)
variable {p : Params} {m : Plane} {G : Orbit} {s x y : ℝ} {z : ℝ → Space}
theorem caught (h:Bay p m) (u:Lee p) (hf:(Limit.fixed (model p)).Finite)
    (H:Cross p m y) (ht:y<x) (hx:x≤h.lip u) :
    HasRay p.field.reverse m x ∧ rayReturn p.field.reverse m x < h.lip u := by
  have hx':=H.ray.pos.trans ht
  obtain ⟨z,hz₀,hz⟩ := Solution.complete (model p) (Lift.up_disk (launch m x))
  have h₀ : affine (z 0)=launch m x := by rw [hz₀,Lift.affine_up]
  have hw : 0<(z 0).2 := by rw [hz₀];exact Wheel.up_pos _
  have hv : compact (model p) (z 0)≠0 := by
    intro he
    have hh := congrArg Prod.snd (finite_zero hw.ne' he).2
    rw [h₀,←evalu,h.launch_rate] at hh
    exact (mul_pos hx' h.upper).ne' hh
  have hz := hz.trajectory hv
  have hs:=h.stay hz hw u hx h₀
  have he:=exterior h H.periodic H.surrounds H.launch_mem H.ray.pos hz hw h₀ ht
  obtain ⟨a,ha,ha₁,ha₂⟩:=previous h u hf hz hw he
    ((eventually_gt_atTop (0:ℝ)).mono fun _ hx=>hs _ (neg_neg_of_pos hx))
  have hw:=hz.height_pos hw
  obtain ⟨b,hb,hb'⟩ := h.before hz (hw _) hx' h₀
  have hc : Continuous (affine ∘ z) := continuous_iff_continuousAt.mpr fun t =>
    (hz.affine_rate (hw t).ne').continuousAt
  let S := Icc a b ∩ {t | m.1≤(affine (z t)).1 ∧ (affine (z t)).2=m.2}
  have hk : IsCompact S := isCompact_Icc.inter_right
    ((isClosed_le continuous_const hc.fst).inter (isClosed_eq hc.snd continuous_const))
  have hi : a∈S := ⟨⟨le_rfl,le_of_not_gt (fun e => (hb' _ ⟨e,ha⟩).ne ha₂)⟩,ha₁.le,ha₂⟩
  obtain ⟨t,ht,hm⟩ := hk.exists_isMaxOn ⟨_,hi⟩ continuous_id.continuousOn
  have hneg := ht.1.2.trans_lt hb
  have hpos := lt_of_le_of_ne ht.2.1 (fun e => hz.affine_moving (hw t).ne' ((show affine (z t)=m from Prod.ext e.symm ht.2.2).symm ▸ (evalu ..).symm.trans h.zero))
  have h₁ := (launch_at ht.2.2).symm
  have hh : ∀ s∈Ioo t 0, affine (z s)∉markRay m := by
    rintro s hs ⟨r,hr,hv⟩
    have hy : (affine (z s)).2=m.2 := by rw [←hv];simp [launch]
    have hs' : s≤b := le_of_not_gt (fun e => (hb' _ ⟨e,hs.2⟩).ne hy)
    have hc : m.1≤(affine (z s)).1 := by rw [←hv];exact le_add_of_nonneg_right hr.le
    exact hs.1.not_ge (hm ⟨⟨ht.1.1.trans hs.1.le,hs'⟩,hc,hy⟩)
  have hr := clock_hit hz hw hneg hh
  rw [h₁,h₀,model_field] at hr
  obtain ⟨hR,hx⟩:=h.back_hit hx' (sub_pos.mpr hpos) hr
  exact ⟨hR,hx.trans_lt ((h.lip_at u _).mp (h₁ ▸ (hs t hneg).2))⟩
end Inlet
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

theorem no_lee (h:Bay c m) (hf:(Limit.fixed (model c)).Finite)
    (hd:Descends c m) (u:Bautin.Sky.Lee c) (hp:0<h.lip u):False:=by
  obtain ⟨x,hx,hr⟩:=hd
  have hy:x<h.lip u := (h.lip_at u _).mp (Inlet.within h u hp hx.periodic hx.surrounds hx.launch_mem)
  have hb (r) (hh:r∈Icc x (h.lip u)) : HasRay c.field.reverse m r:=by
    rcases hh.1.eq_or_lt with rfl|hh'
    · exact (h.back_hit hx.ray.pos hx.ray.pos hx.hit).1
    exact (Inlet.caught h u hf hx hh' hh.2).1
  exact (h.greater_back hx hy hb (fun t ht=>hr t ht.1)).not_gt (Inlet.caught h u hf hx hy le_rfl).2
end Chambers.Ascend.Dune
