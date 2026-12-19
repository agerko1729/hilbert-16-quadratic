import SkiesWillowSafe261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Willow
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

variable {r u:ℝ}

variable {d:ℝ}

open Sycamore (Tile match_fit)

open Basin.Peak (tail tail_le)
open Motion (col col_reg)
open Joint (loc)

open Holly (Touch Drift Below Span Vessel Band Ticket Top)
open Juniper (Good)
open Motion (Q)
variable {a:Base→Plane} {q k:Base} {D:Point→ℝ}

local notation "Solo" => Holly.Alone

theorem lower (hg:Good p y k) (hb:0<col D bias (loc p x)) (hk:col D (0,k) (loc p x)=0):
    ∃q,Good p y q∧col D (0,q) (loc p x)<0:=by
  let z:=fun t:ℝ=>k-t • bias.2
  have hi:Continuous z:=by unfold z;fun_prop
  have hh:Tendsto z (𝓝[>] (0:ℝ)) (𝓝 k):=by
    have he:=hi.tendsto 0;rw [show z 0=k by simp [z]] at he;exact he.mono_left nhdsWithin_le_nhds
  obtain ⟨t,ht,hv⟩:=((hh.eventually hg.near).and self_mem_nhdsWithin).exists
  have he:((0,z t):Point)=(0,k)-t • bias:=Prod.ext (by simp [bias]) rfl
  refine ⟨_,ht,?_⟩
  rw [he,col,map_sub,map_smul,smul_eq_mul,←col,←col,hk]
  exact sub_neg.mpr (mul_pos hv hb)
theorem excluded (hc:Chart p a x D) (hv:Top v f b p (a (base p)) y)
    (hs:AnalyticAt ℝ a (base p)) (he:∀ᶠq in 𝓝 (base p),(fit p q).field.eval (a q)=0)
    (hb:0<col D bias (loc p x)) (hg:Good p y k) (hk:col D (0,k) (loc p x)=0)
    (hh:Close v f b p a x y (Front p a)→Tuned p x D k):False:=by
  rcases choose hv hs.continuousAt he x with hz|⟨T,hT,hu⟩
  · obtain ⟨w,hw⟩:=calibrated hc.reg hb.ne' hk
    exact w.over hg hv hs he (w.safe hc hv hs.continuousAt hw (hh hz)) hz
  obtain ⟨r,hr,hk⟩:=lower hg hb hk
  let h:=straight p x r
  exact h.over hr hv hs he (h.stops hc hv hs.continuousAt hT hk) hu
end Chambers.Skies.Median.Haven.Willow