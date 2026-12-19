import SkiesHollyBeacon261
import SkiesMapleLift261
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

open FourCycles.Confinement FourCycles.Restoration
structure Alone (p:Params) (m:Plane):Prop extends Vessel p m where
  placed:(model p,m)∈Ash.Side 1
namespace Alone
variable (h:Alone p m)
include h
theorem live:model p∈U:=h.placed.2.1
theorem sink:p.field.trace m<0:=by rw [trace];simpa using h.placed.1.2
theorem sizes:(p.field.nest m).encard=1:=by
  rw [←model_field];exact congrArg Prod.snd h.placed.2.2
theorem one:∃x,Cross p m x:=Birch.turn h.zero h.pos (encard_pos.mp (by rw [h.sizes];norm_num))
theorem focus:p.field.trace m^2<4*p.field.det m:=by
  obtain ⟨x,hx⟩:=h.one
  exact (enclosed_good hx.surrounds hx.zero).2
theorem unique (hx:Cross p m x) (hy:Cross p m y):x=y:=by
  have hh: (hits p.field m).Subsingleton:=encard_le_one_iff_subsingleton.mp
    ((hit_count (enclosed_good hx.surrounds hx.zero) (horiz p) h.sink.ne).trans h.sizes.le)
  exact hh ⟨hx.ray,sub_eq_zero.mpr hx.fix⟩ ⟨hy.ray,sub_eq_zero.mpr hy.fix⟩
theorem sharp (hx:Cross p m x):0<deriv (δ p.field m) x:=by
  obtain ⟨t,_,ht,he⟩:=Dune.sink_up hx h.sink
  rw [h.unique ht hx] at he
  exact lt_of_le_of_ne he (Duets.regular_cross h.live hx).symm
theorem climbs:Dune.Climbs p m:=by
  obtain ⟨x,hx⟩:=h.one
  exact ⟨x,hx,fun _ _ hr=>h.sharp hr⟩
theorem signs (ht:x<y) (hh:∀u∈Icc x y,HasRay p.field m u) (hx:0≤δ p.field m x):0<δ p.field m y:=by
  by_contra! hy
  obtain ⟨r,hr,he,hg⟩:=find_cross false (f:=δ p.field m) ht
    (fun u hu=>((hh u hu).regular h.zero).1.sub analyticAt_id) ⟨hx,hy⟩
  exact (h.sharp ⟨h.zero,h.pos,hh _ hr,sub_eq_zero.mp he⟩).not_ge hg
end Alone
namespace Beacon
variable (h:Beacon v p m)
include h
theorem free (hw:∀x,Cross p m x→deriv (δ p.field m) x≠0):¬neutral (model p):=by
  apply Capture.nonneutral_of_hyperbolic
  simp only [model_field]
  intro G hg
  have hs:=h.all hg
  obtain ⟨u,_,hu,he⟩:=launches hg hs
  have hr:=disk_return hg hs h.zero (horiz p) hu (he true) _ ⟨hu,le_rfl⟩
  have hv:=periodic_fixed hg hs h.zero (horiz p) hu (he true)
  have hne:=hw _ ⟨h.zero,h.pos,hr,hv⟩
  rw [delta_eq hr h.zero,sub_ne_zero] at hne
  obtain ⟨Γ,hΓ,hP⟩:=hr.orbit h.zero hv
  have hmem:launch m (u true)∈Γ∩markRay m:=hΓ.symm ▸ mem_singleton _
  rw [hg.eq_of_mem hP.periodic (he true) hmem.1]
  exact ⟨_,_,hP,hne⟩

theorem regular (hn:¬neutral (model p)) (ht:p.field.trace m≠0) (he:¬Nonempty (Bautin.Sky.Flight p)):model p∈U:=by
  apply (regular_iff _).mpr
  rintro (hh|hh|hh|hh)
  · exact h.toVessel.finite ht hh
  · exact h.span.sun.infinity hh
  · exact hn hh
  exact he (h.offshore hh)
end Beacon
end Chambers.Skies.Median.Haven.Holly