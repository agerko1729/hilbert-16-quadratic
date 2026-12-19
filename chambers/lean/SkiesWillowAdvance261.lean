import SkiesWillowFee261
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

variable {G:Set Point}
def Ready (p:Params) (m:Plane):=0<p.α∧∀t,¬Touch p m t
theorem Ready.sink (h:Ready p m) (hv:Vessel p m):p.field.trace m<0:=
  hv.strong (neg_pos.mp ((div_pos_iff_of_pos_right (add_pos zero_lt_one hv.span.pos)).mp h.1))
theorem alone_ready (h:Holly.Alone p m):Ready p m:=
  ⟨div_pos (neg_pos.mpr h.R_A) (add_pos zero_lt_one h.span.pos),fun _ t=>(h.sharp t.hit).ne' t.slope⟩
namespace Ride
variable (h:Ride p x k)
def Safe (a:Base→Plane) (G:Set Point):=∀ᶠw in 𝓝 (loc p x,0),w.1∈G→Holly.Alone (fit p w.1.2) (a w.1.2)→
    0<w.2→Ready (h.line w.1 w.2) (h.mark a w.1 w.2)
include h
theorem advance (hg:Good p y k) (hv:Top v f b p (a (base p)) y)
    (hs:AnalyticAt ℝ a (base p)) (he:∀ᶠq in 𝓝 (base p),(fit p q).field.eval (a q)=0)
    (hn:h.Safe a G):
    ∃t>0,∀ᶠz in 𝓝 (loc p x,y),z∈area v f b p a G→
      z.1.2.1+t*(k.1/2)<(h.F (z.1,t)).1∧Ticket v f b (h.line z.1 t) (h.mark a z.1 t) (probe p y (z,t)):=by
  have hc:ContDiffAt ℝ 1 (fun w:Run=>(h.F w).1-w.2*(k.1/2)) (loc p x,0):=
    (h.smooth.fst.of_le (by norm_num)).sub (contDiffAt_snd.mul contDiffAt_const)
  have h₁:HasDerivAt (fun t=>(h.F (loc p x,t)).1) k.1 0:=h.rate.fst
  have hd:=h₁.fun_sub ((hasDerivAt_id' (0:ℝ)).mul_const (k.1/2))
  have ht:=Vale.signed_c₁ (b:=true) hc (show 0<deriv (fun t=>(h.F (loc p x,t)).1-t*(k.1/2)) 0 by
    rw [hd.deriv];linarith only [hg.up])
  have hU:ContinuousAt step ((loc p x,y),0):=by unfold step;fun_prop
  have hh:=hU.eventually (((h.shift hg hv.toBand hs he).and hn).and ht)
  obtain ⟨T,hT,hK⟩:=Motion.duration (hh.and (h.fees (b:=b) hg hv.paid.1))
  refine ⟨T,hT,?_⟩
  filter_upwards [hK,continuousAt_fst.eventually h.starts] with z hz hZ hu
  have hs:h.line z.1 0=fit p z.1.2:=by unfold line;rw [hZ]
  have hm:h.mark a z.1 0=a z.1.2:=by unfold mark;rw [hZ]
  have hi:Holly.Alone (h.line z.1 0) (h.mark a z.1 0):=by rw [hs,hm];exact hu.2.one
  have hh (t) (ht:t∈Icc 0 T):Ready (h.line z.1 t) (h.mark a z.1 t):=by
    rcases ht.1.eq_or_lt with he|he
    · rw [←he];exact alone_ready hi
    exact (hz _ ht).1.1.2 hu.1 hu.2.one he
  have hv (t) (ht:t∈Icc 0 T):Holly.Move v (h.line z.1) (h.mark a z.1) t:=(hz _ ht).1.1.1 (hh _ ht).1.le
  obtain ⟨hal,hj⟩:=Holly.walk hi hv (fun t ht=>(hh _ ht).sink (hv _ ht).band.toVessel) (by
    intro t ht hk he;obtain ⟨r,hr⟩:=hk.touch he;exact (hh _ (Ioc_subset_Icc_self ht)).2 r hr) hT.le
  rw [hs] at hj
  have he:=right_mem_Icc.mpr hT.le
  refine ⟨?_,⟨(hv _ he).band,hal,hu.2.same.trans (Ash.out_join hj)⟩,(hz _ he).2 hT hu.2.paid⟩
  have hh:= (hz _ he).1.2 hT
  change 0<(h.F (z.1,T)).1-T*(k.1/2)-((h.F (z.1,0)).1-0*(k.1/2)) at hh
  rw [hZ] at hh;linarith only [hh]
end Ride
end Chambers.Skies.Median.Haven.Willow