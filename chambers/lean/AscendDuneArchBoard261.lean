import AscendDuneArchGap261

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

namespace Arch
def Falling (c:Params) (m:Plane):=∀x,Cross c m x→deriv (Δ c m) x<0
theorem Falling.single (h:Falling c m) (hx:Cross c m x) (hy:Cross c m y):x=y:=by
  have hn {x y:ℝ} (hx:Cross c m x) (hy:Cross c m y) (hg:x<y):False:=by
    obtain ⟨r,hr,hS⟩:=Duets.longer hy
    have hs:Duets.Span c m x y:=fun _ hv=>hS _ ⟨hx.ray.pos.trans_le hv.1,hv.2.trans hr.le⟩
    obtain ⟨t,ht,h₀,h₁⟩ := find_cross true (f:=Δ c m) hg
      (fun t ht=>((hs t ht).regular hx.zero).1.sub analyticAt_id)
      ⟨(sub_eq_zero.mpr hx.fix).le,(sub_eq_zero.mpr hy.fix).ge⟩
    exact (h t ⟨hx.zero,hx.pos,hs _ ht,sub_eq_zero.mp h₀⟩).not_ge h₁
  exact le_antisymm (le_of_not_gt (hn hy hx)) (le_of_not_gt (hn hx hy))
theorem Falling.rig (h:Falling c m) (k:Board c m R) (ht:0<c.field.trace m):Rig 1 false c:=by
  obtain ⟨x,hx⟩:=k.cross ht
  have hk:=strong_orbit hx.periodic hx.zero (horiz c) ht.ne' hx.surrounds
  have h₁:(c.field.nest m).encard=1:=by
    apply encard_eq_one.mpr
    refine ⟨_,Set.Subset.antisymm ?_ (singleton_subset_iff.mpr hk)⟩
    intro G hG
    obtain ⟨u,_,hu,hv⟩:=launches hG.1.1 hG.2.2
    have hr:=disk_return hG.1.1 hG.2.2 hx.zero (horiz c) hu (hv true) _ ⟨hu,le_rfl⟩
    have hy:=periodic_fixed hG.1.1 hG.2.2 hx.zero (horiz c) hu (hv true)
    have he:=h.single ⟨hx.zero,hx.pos,hr,hy⟩ hx
    have hh:=hv true
    rw [he] at hh
    exact mem_singleton_iff.mpr (hG.1.1.eq_of_mem hx.periodic hh hx.launch_mem)
  have hl:=k.toGood.regular k.upper k.zero ht.ne' k.safe (fun _ hu=>(h _ hu).ne) k.top.lower
  obtain ⟨z,hz,he⟩ := k.rear
  refine ⟨m,z,⟨k.toSun,hl,k.pure,k.upper,k.zero,hz,he,?_⟩,ht,k.toGood.back he hz⟩
  unfold sizes
  rw [model_field,k.top.only k.toGood k.upper k.zero,h₁];rfl
theorem puncture (h:Pontoon v)
    (hh:∀ᶠw in 𝓝 v,∀m R,Board (param w) m R→0<(param w).field.trace m→Falling (param w) m):
    Nurture 1 false v:=by
  obtain ⟨m,R,h,ht⟩:=h
  have he:=(evalu ..).symm.trans h.zero
  obtain ⟨a,ha,hu,hz,_⟩:=Shelf.branch h.left h.upper h.zero ((determinant ..).trans_gt (h.pure _ he))
  rw [←ha] at h ht
  filter_upwards [h.around hu ht,hz,hh] with w hw hz hu he
  have hd:=hw hz
  rw [←Shelf.height_form,←height_eq hd.toSun.range] at he
  have hr:=hd.toGood.heat hd.upper hd.zero he
  exact (hu _ _ hd hr).rig hd hr
end Arch
end Chambers.Ascend.Dune
