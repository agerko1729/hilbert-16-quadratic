import ZephyrGlenDry261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {q0 : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} 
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

open Bautin.Sky (Tent res off g)
local notation "δ₀" => Bautin.Sky.dip
namespace Zephyr
variable {p d:Params} {s w:ℝ}

namespace Glen
open Stream.Rill
variable {t:ℝ} {i:Plane} {B:ℝ}
def soilT (p:Params) (i:Plane) (w:Plane):=(b p w.1-Stream.Rill.weight i w.2)*w.2^2-
 (1+w.2)*(p.C*w.2^2+p.t^2*((1+p.q)*(1-a p w.1)*w.2-p.q*a p w.1))
theorem soil_cont (p:Params) (i:Plane):Continuous (soilT p i):=by
  unfold soilT a b Stream.Rill.weight
  fun_prop
theorem bed_eq (h:Sun p) (ht:0≤t) (y:ℝ):bed (run p t) i y=soilT p i (t,y):=by
  rw [bed,(places h ht).2];rfl
def capT (p:Params) (i:Plane) (w:Plane):=soilT p i (w.1,min w.2 (a p w.1))
theorem cap_cont (p:Params) (i:Plane):Continuous (capT p i):=by
  apply (soil_cont p i).comp
  unfold a;fun_prop
theorem pos_cap (h:Sun p) (ht:0≤t) (hg:Green (run p t) i) (hy:-1≤y):0<capT p i (t,y):=by
  change 0<soilT p i (t,min y (a p t))
  rw [←bed_eq h ht]
  exact hg _ ⟨le_min hy (by linarith only [zone_pos h (within h ht)]),min_le_right _ _⟩
theorem green_near (h:Sun p) (ht:0≤t) (hg:Green (run p t) i):∀ᶠu in 𝓝 t,0≤u→Green (run p u) i:=by
  have hh:∀ᶠu in 𝓝 t,∀y∈Icc (-1:ℝ) (a p t+1),0<capT p i (u,y):=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro y hy
    exact (cap_cont p i).continuousAt.eventually_mem (Ioi_mem_nhds (pos_cap h ht hg hy.1))
  filter_upwards [hh,(aD h t).continuousAt.eventually_mem (Iio_mem_nhds (lt_add_one _))] with u hu hA ht y hy
  have hya:y≤a p u:=hy.2
  simpa only [capT,min_eq_left hya,←bed_eq h ht] using hu _ ⟨hy.1,hya.trans (le_of_lt hA)⟩
theorem limit_dry (h:Sun p) (ht:0<t) (hg:∀u∈Ico 0 t,Green (run p u) i):Dry (run p t) i:=by
  intro y hy
  have hya:y≤a p t:=hy.2
  have hh:ContinuousAt (fun u=>capT p i (u,y)) t:=(cap_cont p i).continuousAt.comp (continuousAt_id.prodMk continuousAt_const)
  have he:0≤capT p i (t,y):=by
    apply ge_of_tendsto (hh.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio t)))
    filter_upwards [Ioo_mem_nhdsLT ht] with u hu
    exact (pos_cap h hu.1.le (hg _ (Ioo_subset_Ico_self hu)) hy.1).le
  simpa only [capT,min_eq_left hya,←bed_eq h ht.le] using he

end Glen

end Zephyr
end Chambers.Ascend.Dune
