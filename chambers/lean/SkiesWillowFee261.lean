import SkiesWillowRide261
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

open Holly (Touch Drift Below Alone Span Vessel Band Ticket Top)
open Juniper (Good)
open Motion (Q)
variable {a:Base→Plane} {q k:Base} {D:Point→ℝ}

abbrev Site:=Point×ℝ
def area (v:Deck) (f:Coeff) (b:ℝ) (p:Params) (a:Base→Plane) (G:Set Point):Set Site:=
  {w|w.1∈G∧Ticket v f b (fit p w.1.2) (a w.1.2) w.2}
def step (w:Site×ℝ):Run:=(w.1.1,w.2)
def probe (p:Params) (y:ℝ) (w:Site×ℝ):=w.1.2-w.2*Birch.slide p y
namespace Ride
variable (h:Ride p x k)
def fee (y:ℝ) (w:Site×ℝ):=well (fit p (h.F (step w))) (probe p y w)
include h
theorem feeD (y:ℝ):HasDerivAt (fun t=>h.fee y ((loc p x,y),t)) (Juniper.gain p y k) 0:=by
  have hd:HasDerivAt (fun t=>probe p y ((loc p x,y),t)) (-Birch.slide p y) 0:=by
    simpa [probe] using ((hasDerivAt_id' (0:ℝ)).mul_const (Birch.slide p y)).const_sub y
  apply (Sycamore.depth_D h.rate hd h.start (y:=y) (by simp [probe])).congr_deriv
  unfold Juniper.gain;ring
theorem fees (hg:Good p y k) (hy:y∈Ioo (0:ℝ) 1):
    ∀ᶠw in 𝓝 ((loc p x,y),0),0<w.2→Holly.Charge b (fit p w.1.1.2) w.1.2→
      Holly.Charge b (fit p (h.F (step w))) (probe p y w):=by
  let q:Site×ℝ:=((loc p x,y),0)
  have hP:ContDiffAt ℝ 1 (probe p y) q:=by unfold probe;fun_prop
  have hT:ContDiffAt ℝ 1 step q:=by unfold step;fun_prop
  have hC:ContDiffAt ℝ 1 (h.fee y) q:=by
    have hU:ContDiffAt ℝ 1 (fun z:Site×ℝ=>(h.F (step z),probe p y z)) q:=
      ((h.smooth.of_le (by norm_num)).comp q hT).prodMk hP
    have hB:ContDiff ℝ 1 (fun z:Tile=>well (fit p z.1) z.2):=(well_reg p).of_le (by simp)
    have he:=hB.contDiffAt.comp q hU
    simp only [Function.comp_def] at he
    exact he
  have hu:=Vale.signed_c₁ (x:=(loc p x,y)) (b:=false) hC ((h.feeD y).deriv.trans_lt hg.low)
  have hz:probe p y q∈Ioo (0:ℝ) 1:=by simpa [q,probe] using hy
  filter_upwards [hu,hP.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hz),
    hT.continuousAt.fst.eventually h.starts] with w hu hz hi ht hh
  have hd:h.fee y w<h.fee y (w.1,0):=sub_neg.mp (hu ht)
  have he:h.fee y (w.1,0)=well (fit p w.1.1.2) w.1.2:=by
    change h.F (w.1.1,0)=_ at hi
    simp [fee,step,probe,hi]
  exact ⟨hz,(hd.trans_eq he).le.trans hh.2.1,hh.2.2⟩
end Ride
end Chambers.Skies.Median.Haven.Willow