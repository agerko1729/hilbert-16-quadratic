import SkiesHazelFee261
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

variable {G:Set View}
namespace Ride
variable (h:Ride p x k)
def Safe (a:Data→Plane) (G:Set View):=∀ᶠw in 𝓝 (site p x,0),w.1∈G→Holly.Alone (fitP p w.1.2) (a w.1.2)→
    0<w.2→Willow.Ready (h.line w.1 w.2) (h.mark a w.1 w.2)
include h
theorem advance (hg:Good p y k) (hv:Top v f b p (a (loadP p)) y)
    (hs:AnalyticAt ℝ a (loadP p)) (he:∀ᶠq in 𝓝 (loadP p),(fitP p q).field.eval (a q)=0)
    (hn:h.Safe a G):
    ∃t>0,∀ᶠz in 𝓝 (site p x,y),z∈area v f b p a G→
      value z.1.2+t*(rise p k/2)<value (h.F (z.1,t))∧Ticket v f b (h.line z.1 t) (h.mark a z.1 t) (probe p y (z,t)):=by
  have hc:ContDiffAt ℝ 1 (fun w:Run=>value (h.F w)-w.2*(rise p k/2)) (site p x,0):=
    (((h.smooth.snd.fst.neg.mul h.smooth.fst).of_le (by norm_num))).sub (contDiffAt_snd.mul contDiffAt_const)
  have hₐ:HasDerivAt (fun t=>(h.F (site p x,t)).1) k.1 0:=h.rate.fst
  have hcd:HasDerivAt (fun t=>(h.F (site p x,t)).2.1) k.2.1 0:=h.rate.snd.fst
  have h₁:HasDerivAt (fun t=>value (h.F (site p x,t))) (rise p k) 0:=by
    apply (hcd.neg.fun_mul hₐ).congr_deriv
    simp [h.start,loadP,rise];ring
  have hd:=h₁.fun_sub ((hasDerivAt_id' (0:ℝ)).mul_const (rise p k/2))
  have ht:=Vale.signed_c₁ (b:=true) hc (show 0<deriv (fun t=>value (h.F (site p x,t))-t*(rise p k/2)) 0 by
    rw [hd.deriv];linarith only [hg.up])
  have htC:=Vale.signed_c₁ (b:=true) (h.smooth.snd.fst.of_le (show (1:WithTop ℕ∞)≤2 by norm_num)) (hcd.deriv.trans_gt hg.move)
  have hU:ContinuousAt step ((site p x,y),0):=by unfold step;fun_prop
  have hh:=hU.eventually (((h.shift hg hv.toBand hs he).and hn).and (ht.and htC))
  obtain ⟨T,hT,hK⟩:=Motion.duration (hh.and (h.fees (b:=b) hg hv.paid.1))
  refine ⟨T,hT,?_⟩
  filter_upwards [hK,continuousAt_fst.eventually h.starts] with z hz hZ hu
  have hs:h.line z.1 0=fitP p z.1.2:=by unfold line;rw [hZ]
  have hm:h.mark a z.1 0=a z.1.2:=by unfold mark;rw [hZ]
  have hi:Holly.Alone (h.line z.1 0) (h.mark a z.1 0):=by rw [hs,hm];exact hu.2.1.one
  have hh (t) (ht:t∈Icc 0 T):Willow.Ready (h.line z.1 t) (h.mark a z.1 t):=by
    rcases ht.1.eq_or_lt with he|he
    · rw [←he];exact alone_ready hi
    exact (hz _ ht).1.1.2 hu.1 hu.2.1.one he
  have hv (t) (ht:t∈Icc 0 T):Holly.Move (dock v (h.line z.1 t)) (h.line z.1) (h.mark a z.1) t:=(hz _ ht).1.1.1 (hh _ ht).1.le
  obtain ⟨hal,hj⟩:=walk hi hv (fun t ht=>(hh _ ht).sink (hv _ ht).band.toVessel) (by
    intro t ht hk he;obtain ⟨r,hr⟩:=hk.touch he;exact (hh _ (Ioc_subset_Icc_self ht)).2 r hr) hT.le
  rw [hs] at hj
  have he:=right_mem_Icc.mpr hT.le
  have hC:0<(h.F (z.1,T)).2.1-(h.F (z.1,0)).2.1:=(hz _ he).1.2.2 hT
  rw [hZ] at hC
  refine ⟨?_,⟨⟨(hv _ he).band,hal,hu.2.1.same.trans (Ash.out_join hj)⟩,(hz _ he).2 hT hu.2.1.paid⟩,
    hu.2.2.1,hu.2.2.2.trans (sub_pos.mp hC).le⟩
  have hh:= (hz _ he).1.2.1 hT
  change 0<value (h.F (z.1,T))-T*(rise p k/2)-(value (h.F (z.1,0))-0*(rise p k/2)) at hh
  rw [hZ] at hh;linarith only [hh]
end Ride
end Chambers.Skies.Median.Haven.Hazel