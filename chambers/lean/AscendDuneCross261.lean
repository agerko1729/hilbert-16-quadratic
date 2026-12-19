import AscendDuneEaves261
import AscendDunePool261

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

def Climbs (c : Params) (m : Plane) := ∃x,Cross c m x ∧
  ∀y,x≤y → Cross c m y → 0<deriv (Confinement.delta c.field m) y

theorem no_roof (h : Well c m) (hp : Pure (model c)) (hd : Climbs c m)
    (u : Roof c) (hp' : 0<h.roof u) : False := by
  obtain ⟨x,hx,hr⟩ := hd
  let R := h.roof u
  have ht : x<R := (h.roof_at u _).mp (Eaves.within h u hp' hx.periodic hx.surrounds hx.launch_mem)
  have hf := h.region.finite_fixed hp
  have hc {r : ℝ} (he : r∈Ioc x R) := Eaves.hit h hx he.1 u hf ⟨hx.ray.pos.trans he.1,he.2⟩
  have ha (r) (he : r∈Icc x R) : HasRay c.field m r := by
    rcases eq_or_lt_of_le he.1 with rfl|hg
    · exact hx.ray
    obtain ⟨_,_,_,_,_,_,_,h₁,_⟩ := hc ⟨hg,he.2⟩
    exact h₁
  obtain ⟨_,_,_,_,_,_,_,_,h₁⟩ := hc ⟨ht,le_rfl⟩
  obtain ⟨t,hs,he,hg⟩ := find_cross false (f:=Δ c m) ht
    (fun y hy=>((ha y hy).regular h.zero).1.sub analyticAt_id)
    ⟨(sub_eq_zero.mpr hx.fix).ge,(sub_neg.mpr h₁).le⟩
  exact (hr t hs.1 ⟨h.zero,h.upper,ha _ hs,sub_eq_zero.mp he⟩).not_ge hg

theorem Glass.ones (h : Glass 1 c m z) (hs : Cross c m x) (ht : Cross c m y) : x=y := by
  have hg := enclosed_good hs.surrounds hs.zero
  have hh : c.field.trace m≠0 := by
    intro hn
    exact (regular_iff _).mp h.live (.inl ⟨m,(evalu _ _).symm.trans h.zero,.inr ⟨(h.pure _ ((evalu ..).symm.trans h.zero)),(trace ..).symm.trans hn⟩⟩)
  have hn := (hit_count hg (horiz c) hh).trans_eq h.nest
  exact encard_le_one_iff_subsingleton.mp hn ⟨hs.ray,sub_eq_zero.mpr hs.fix⟩ ⟨ht.ray,sub_eq_zero.mpr ht.fix⟩

theorem Glass.cross (h : Glass n c m z) (hn:n≠0) : ∃x,Cross c m x := by
  obtain ⟨_,hg⟩ := h.mark hn
  exact crossed h.zero h.up hg.1.1 hg.2.2

theorem Backing.falls (h : Backing 1 false c m z) : Descends c m := by
  obtain ⟨x,hx⟩ := h.toGlass.cross (by decide)
  obtain ⟨t,ht,he⟩ := Duets.source_falling hx h.signed
  refine ⟨t,ht,fun y _ hy=>?_⟩
  rw [h.toGlass.ones hy ht]
  exact he.lt_of_ne (regular_cross h.live ht)

theorem sink_up (hx : Cross c m x) (ht : c.field.trace m<0) :
    ∃y,y≤x ∧ Cross c m y ∧ 0≤deriv (Δ c m) y := by
  obtain ⟨L,R,hL,hl,hr,hleft,_,hret⟩ := sink_window hx ht hx.ray.pos le_rfl
  have hv (t : ℝ) (hh : t∈Icc L x) := hret t ⟨hL.trans_le hh.1,hh.2.trans hr.le⟩
  obtain ⟨r,hr,he,hd⟩ := find_cross true (f:=Δ c m) hl
    (fun y hy=>((hv y hy).regular hx.zero).1.sub analyticAt_id)
    ⟨hleft.le,(sub_eq_zero.mpr hx.fix).ge⟩
  exact ⟨_,hr.2,⟨hx.zero,hx.pos,hv _ hr,sub_eq_zero.mp he⟩,hd⟩
theorem Backing.rises (h : Backing 1 true c m z) : Climbs c m := by
  obtain ⟨x,hx⟩ := h.toGlass.cross (by decide)
  obtain ⟨t,_,ht,he⟩ := sink_up hx h.signed
  refine ⟨t,ht,fun y _ hy=>?_⟩
  rw [h.toGlass.ones hy ht]
  exact he.lt_of_ne (regular_cross h.live ht).symm
end Chambers.Ascend.Dune
