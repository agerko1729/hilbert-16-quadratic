import SkiesHollySeries261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Holly
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)
open Larch (Bank Proper Sap Grove)

variable {m:Plane} {I J L R:ℝ}
open FourCycles FourCycles.One.Stable
open FourCycles.Confinement (disk_return horiz)
open Vale (Core Under)

variable {b:ℝ}

open Sycamore (Twin Plot Banked Pass)
variable {g:ℝ→Params} {t s:ℝ} {n:ℝ→Plane}

variable {a r u:ℝ}

variable {d:ℝ}

open Sycamore (Tile match_fit)

open FourCycles.Confinement FourCycles.Restoration Ascend.Motion
namespace Touch
variable (h:Touch p m x)
include h
theorem guarded (ht:p.field.trace m<0) (hv:Cross p m y) (hn:x≠y):
    iteratedDeriv 2 (δ p.field m) x≠0∧deriv (δ p.field m) y≠0:=by
  have hp: p.admissible:=(h.region.mode h.hit ht h.slope.le).resolve_right (fun e=>h.span.q.not_ge e.2.2.1.le)
  have he:p.nonexceptional:=(h.span.C.trans_le (div_nonneg h.span.q.le (sq_nonneg _))).ne
  have hb:Cross p m (max x y):=by rcases max_choice x y with he|he <;>rw [he];exact h.hit;exact hv
  obtain ⟨l,r,h₁,hl,hr,hleft,hright,hret⟩:=Ascend.sink_window hb ht (lt_min h.hit.ray.pos hv.ray.pos) min_le_max
  have hu:∀z∈Icc l r,HasRay p.field m z:=fun z hz=>hret z ⟨h₁.trans_le hz.1,hz.2⟩
  have hs:p.field.attractingFocus m:=⟨enclosed_good h.hit.surrounds h.zero,ht⟩
  have ht:=Ascend.sink_bound (.inl hp) hs h.pos hu hleft hright
    (fun _ u=>Ascend.sink_cubic hp he hs h.pos (hu _ (Ioo_subset_Icc_self u.1.1.1)) u)
  have hx:Neutral (δ p.field m) l r x:=⟨⟨⟨hl.trans_le (min_le_left _ _),(le_max_left _ _).trans_lt hr⟩,
    sub_eq_zero.mpr h.hit.fix⟩,h.slope⟩
  have hy:ZeroAt (δ p.field m) l r y:=⟨⟨hl.trans_le (min_le_right _ _),(le_max_right _ _).trans_lt hr⟩,sub_eq_zero.mpr hv.fix⟩
  refine ⟨fun he=>ht (.inr (.inr (.inr (.inl ⟨x,y,hn,⟨hx,he⟩,hy⟩)))),fun hd=>?_⟩
  have hz:Neutral (δ p.field m) l r y:=⟨hy,hd⟩
  rcases lt_or_gt_of_ne hn with h|h
  · exact ht (.inr (.inr (.inl ⟨x,y,h,hx,hz⟩)))
  exact ht (.inr (.inr (.inl ⟨y,x,h,hz,hx⟩)))
theorem unique (ht:p.field.trace m<0) (hg:Touch p m y):x=y:=
  by_contra fun e=>(h.guarded ht hg.hit e).2 hg.slope
end Touch
end Chambers.Skies.Median.Haven.Holly