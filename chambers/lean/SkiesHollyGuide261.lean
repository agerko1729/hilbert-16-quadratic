import SkiesHollyHill261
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

def keep (p:Params):Plane:=Classical.epsilon (Vessel p)
theorem Span.kept (h:Span p):Vessel p (keep p):=by
  obtain ⟨r,_,_⟩:=h.supply
  exact Classical.epsilon_spec ⟨root p r.d,h,equilibrium r.top.ne' r.rd,r.top⟩
theorem Vessel.keep_eq (h:Vessel p m):keep p=m:=h.bay.unique _ h.span.kept.pos h.span.kept.zero
theorem keep_at {z:ℝ→Base} (h:∀t,Span (fit p (z t))) (hc:ContinuousAt z t):
    ContinuousAt (fun t=>keep (fit p (z t))) t:=by
  have hv:=(h t).kept
  obtain ⟨a,ha,hs,he,_⟩:=Ascend.branch (p:=p) (v:=z t) hv.span.bank.ne' hv.pos hv.zero hv.det
  have hy:0<(a (z t)).2:=by rw [ha];exact hv.pos
  have hb:(fun t=>a (z t))=ᶠ[𝓝 t] (fun t=>keep (fit p (z t))):=by
    filter_upwards [hc.eventually he,hc.eventually (hs.continuousAt.snd.eventually_const_lt hy)] with s he hy
    exact ((h s).kept.bay.unique _ hy he)
  exact (hs.continuousAt.comp hc).congr_of_eventuallyEq hb.symm
def gate (p:Params) (d t:ℝ):=max 0 (min t (peak p d))
def guide (p:Params) (d t:ℝ):=keep (climb p d (gate p d t))
theorem clip (ht:t∈Icc 0 (peak p d)):gate p d t=t:=by rw [gate,min_eq_left ht.2,max_eq_right ht.1]
theorem climb_base (p:Params) (d:ℝ):Continuous (fun t=>base (climb p d t)):=by
  unfold base climb;dsimp;fun_prop
theorem climb_ct (p:Params) (d:ℝ):Continuous (fun t=>model (climb p d t)):= (fit_cont p).comp (climb_base p d)
namespace Hill
variable (h:Hill v p m y d)
include h
theorem band (ht:t∈Icc 0 (peak p d)):Band v (climb p d t) (guide p d t):=by
  rw [guide,clip ht]
  exact ⟨(h.shape ht).kept,h.go,h.positive ht,h.prior⟩
theorem begin:guide p d 0=m:=by rw [guide,clip ⟨le_rfl,h.height.le⟩,climb_zero];exact h.one.toVessel.keep_eq
theorem ct:Continuous (guide p d):=by
  have hk:Continuous (gate p d):=by unfold gate;fun_prop
  have hs (s:ℝ):Span (climb p d (gate p d s)):=h.shape ⟨le_max_left ..,max_le h.height.le (min_le_right ..)⟩
  exact continuous_iff_continuousAt.mpr (fun t=>keep_at (p:=p) (z:=fun u=>base (climb p d (gate p d u))) hs
    ((climb_base p d).comp hk).continuousAt)
theorem sink (ht:t∈Ico 0 (peak p d)):(climb p d t).field.trace (guide p d t)<0:=
  (h.band (Ico_subset_Icc_self ht)).toVessel.strong (h.deep ht.2)
theorem endpt:guide p d (peak p d)=vertex (climb p d (peak p d)):=
  (h.band ⟨h.height.le,le_rfl⟩).toVessel.center h.top
end Hill
end Chambers.Skies.Median.Haven.Holly