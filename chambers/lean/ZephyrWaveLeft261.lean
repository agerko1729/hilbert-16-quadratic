import ZephyrWaveTrigger261
import AscendDuneSillTrack261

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
variable {p:Params} {s w:ℝ}

namespace Tidepool
open Stream (P)
open Stream.Rill
open Arch.Arc.Loom (Scene)
open Slope (Peak)
open Slope.Ridge (pay)
variable {u d:Base} {t e T:ℝ} {i:Plane}
open Arch.Arc.Loom (Road Window path_reg route_reg road)
open Metric
variable {u₀:Shelf.Site} {D:Shelf.Site→ℝ} {S:Set Shelf.Site}
def Left (f:Coeff) (D:Shelf.Site→ℝ) (u₀:Shelf.Site):=∃ᶠv in 𝓝 u₀,D v<0∧Stays 1 true f (param v)
theorem ride (h:Road D u₀) (hC:Convex ℝ S)
    (hT:∀v∈S,ContinuousAt h.inv v ∧ (v.2.2.2≠0→Touch 1 true f (h.inv v)→Rig 1 true (param (h.inv v))))
    {a z:Shelf.Site} (ha:a∈S) (hz:z∈S) (ht:a.2.2.2<0) (he:z.2.2.2<0)
    (hh:Stays 1 true f (param (h.inv a))):Stays 1 true f (param (h.inv z)):=by
  let g:=h.inv ∘ Arch.Arc.Loom.path a z
  have hp {t:ℝ} (ht:t∈Icc 0 1):Arch.Arc.Loom.path a z t∈S:=hC ha hz (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hr:∀t∈Icc 0 1,ContinuousAt g t:=fun _ ht=>(hT _ (hp ht)).1.comp (path_reg _ _).continuousAt
  have h₀:Stays 1 true f (param (g 0)):=by simpa [g] using hh
  have h₁:Stays 1 true f (param (g 1)):=by
    apply follow h₀ hr _ 1 ⟨zero_le_one,le_rfl⟩
    intro t ht'
    apply (hT _ (hp (Ioc_subset_Icc_self ht'))).2
    change (1-t)*a.2.2.2+t*z.2.2.2≠0
    exact (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht'.2) ht.le) (mul_neg_of_pos_of_neg ht'.1 he)).ne
  simpa [g] using h₁

theorem step (h:Window 1 true f D u₀) (he:Left f D u₀):∀ᶠv in 𝓝 u₀,D v<0→Stays 1 true f (param v):=by
  obtain ⟨r⟩:=road h.smooth h.axis
  let w:=Arch.Arc.Loom.route D u₀
  have hv:Tendsto r.inv (𝓝 w) (𝓝 u₀):=by simpa only [r.origin] using r.smooth.continuousAt.tendsto
  have hk:∀ᶠz in 𝓝 w,ContinuousAt r.inv z ∧ (z.2.2.2≠0→Touch 1 true f (r.inv z)→Rig 1 true (param (r.inv z))):=by
    filter_upwards [r.smooth.eventually_analyticAt,hv.eventually h.valid,r.value] with z hs ht he
    exact ⟨hs.continuousAt,fun hh=>ht.2 (he.trans_ne hh)⟩
  obtain ⟨R,hR,hK⟩:=Metric.mem_nhds_iff.mp hk
  have hr:∀ᶠv in 𝓝 u₀,Arch.Arc.Loom.route D v∈Metric.ball w R∧r.inv (Arch.Arc.Loom.route D v)=v:=
    ((route_reg h.smooth).continuousAt.eventually_mem (Metric.ball_mem_nhds w hR)).and r.same
  obtain ⟨a,⟨h₀,h₁⟩,h₂,h₃⟩:=(he.and_eventually hr).exists
  filter_upwards [hr] with z hz he
  rw [←hz.2]
  exact ride r (convex_ball _ _) (fun _ h=>hK h) h₂ hz.1 h₀ he (by rwa [h₃])
theorem Left.touch (h:Left f D u₀):Touch 1 true f u₀:=h.mono fun _ he=>he.2
theorem closed_left (f:Coeff) (D:Shelf.Site→ℝ):IsClosed {v|Left f D v}:=by
  rw [show {v|Left f D v}=closure {v|D v<0∧Stays 1 true f (param v)} by ext;exact mem_closure_iff_frequently.symm]
  exact isClosed_closure
end Tidepool

end Zephyr
end Chambers.Ascend.Dune
