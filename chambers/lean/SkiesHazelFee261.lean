import SkiesHazelRide261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Hazel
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

open Holly (Span Vessel Band Touch)
open Ash.March (matchAt)
open Basin.Peak (tail tail_le)
open Motion (col col_reg)
open Willow (Center)
variable {a:Data→Plane} {q k:Data}
local notation "Solo" => Holly.Alone
open Willow (Ready alone_ready zone Fix fix)
variable {D:View→ℝ}

abbrev Pose:=View×ℝ
def area (v:Deck) (f:Coeff) (b:ℝ) (p:Params) (a:Data→Plane) (G:Set View):Set Pose:=
  {w|w.1∈G∧Ticket v f b (fitP p w.1.2) (a w.1.2) w.2}
def step (w:Pose×ℝ):Run:=(w.1.1,w.2)
def probe (p:Params) (y:ℝ) (w:Pose×ℝ):=w.1.2-w.2*Birch.slide p y
namespace Ride
variable (h:Ride p x k)
def fee (y:ℝ) (w:Pose×ℝ):=well (fitP p (h.F (step w))) (probe p y w)
include h
theorem feeD (y:ℝ):HasDerivAt (fun t=>h.fee y ((site p x,y),t)) (gain p y k) 0:=by
  have hd:HasDerivAt (fun t=>probe p y ((site p x,y),t)) (-Birch.slide p y) 0:=by
    simpa [probe] using ((hasDerivAt_id' (0:ℝ)).mul_const (Birch.slide p y)).const_sub y
  let j:=fun t=>h.F (site p x,t)
  let u:=fun t=>probe p y ((site p x,y),t)
  have hz:j 0=loadP p:=h.start
  have h₀:u 0=y:=by simp [u,probe]
  have hr:HasDerivAt (fun t=>bare (j t)) (bare k) 0:=h.rate.fst.prodMk h.rate.snd.snd
  have hj:=Sycamore.depth_D (p:=p) hr hd (show bare (j 0)=base p by rw [hz];rfl) h₀
  have hc:HasDerivAt (fun t=>((j t).2.1-p.C)*(u t)^4) (k.2.1*y^4) 0:=by
    have ha:HasDerivAt (fun t=>(j t).2.1) k.2.1 0:=h.rate.snd.fst
    apply ((ha.sub_const _).fun_mul (hd.pow 4)).congr_deriv
    simp [hz,loadP,probe]
  have he:(fun t=>h.fee y ((site p x,y),t))=(fun t=>well (fit p (bare (j t))) (u t)+((j t).2.1-p.C)*(u t)^4):=by
    ext t
    change well (fitP p (j t)) (u t)=_
    simp only [well,FourCycles.Confinement.c₁,FourCycles.Confinement.c₂,Params.t,fitP,fit,pack,Basin.form,bare]
    ring
  rw [he]
  apply (hj.fun_add hc).congr_deriv
  unfold gain Juniper.gain;ring
theorem fees (hg:Good p y k) (hy:y∈Ioo (0:ℝ) 1):
    ∀ᶠw in 𝓝 ((site p x,y),0),0<w.2→Holly.Charge b (fitP p w.1.1.2) w.1.2→
      Holly.Charge b (fitP p (h.F (step w))) (probe p y w):=by
  let q:Pose×ℝ:=((site p x,y),0)
  have hP:ContDiffAt ℝ 1 (probe p y) q:=by unfold probe;fun_prop
  have hT:ContDiffAt ℝ 1 step q:=by unfold step;fun_prop
  have hC:ContDiffAt ℝ 1 (h.fee y) q:=by
    have hU:ContDiffAt ℝ 1 (fun z:Pose×ℝ=>(h.F (step z),probe p y z)) q:=
      ((h.smooth.of_le (by norm_num)).comp q hT).prodMk hP
    have hB:ContDiff ℝ 1 (fun z:Site=>well (fitP p z.1) z.2):=by
      simp only [well,FourCycles.Confinement.c₁,FourCycles.Confinement.c₂,Params.t,fitP,pack,Basin.form];fun_prop
    have he:=hB.contDiffAt.comp q hU
    simp only [Function.comp_def] at he
    exact he
  have hu:=Vale.signed_c₁ (x:=(site p x,y)) (b:=false) hC ((h.feeD y).deriv.trans_lt hg.low)
  have hz:probe p y q∈Ioo (0:ℝ) 1:=by simpa [q,probe] using hy
  filter_upwards [hu,hP.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hz),
    hT.continuousAt.fst.eventually h.starts] with w hu hz hi ht hh
  have hd:h.fee y w<h.fee y (w.1,0):=sub_neg.mp (hu ht)
  have he:h.fee y (w.1,0)=well (fitP p w.1.1.2) w.1.2:=by
    change h.F (w.1.1,0)=_ at hi
    simp [fee,step,probe,hi]
  exact ⟨hz,(hd.trans_eq he).le.trans hh.2.1,hh.2.2⟩
end Ride
end Chambers.Skies.Median.Haven.Hazel