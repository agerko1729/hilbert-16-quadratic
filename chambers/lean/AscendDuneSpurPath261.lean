import AscendDuneSpurDistrict261
import AscendDuneSpurShift261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D
namespace Arch
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open FourCycles (Params)
open Channel (Drag Hitch)
open Bautin.Sky (Mismatch)
variable {v:Shelf.Site}

open FourCycles.One (largeRadius index)
variable {a b:ℝ}

open Dune.Course (Lift Track pace power coeff transport)
variable {g:ℝ→Params} {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}

namespace Arc
open FourCycles Confinement Restoration One.Stable
open Load (Thread)
variable {b:Positive.Profile} {E:ℝ}

open FourCycles.Variation (κ)
open Motion (col Q)
open Joint (loc)

namespace Loom
open Knit (Key put key)
variable {u w:Shelf.Site} {D:Shelf.Site→ℝ}

namespace Spur
open scoped ContDiff
local notation "bp"=>Ascend.base
variable {a:Scene p m}
local notation "atp"=>Joint.loc

namespace Close
open Motion (Fix)
variable {y L R :ℝ} {D G:ℝ→ℝ}

variable (k:Slide a x) {v:Pair}
def roadP (v:Pair×ℝ):=(k.path v).1
def heightP (v:(Pair×ℝ)×ℝ):= -a.slope (roadP k (v.1.1,v.2),v.1.2)
theorem shrink (j:Tip p m x):∃T>0,∃S∈𝓝 x,∀ᶠv in 𝓝 (pivot p x),∀s∈Ioc 0 T,∀t∈S,
    a.slope (roadP k (v,s),t)<a.slope (v.1,t):=by
  let y:=pivot p x
  have hv:AnalyticAt ℝ (heightP k) ((y,x),0):=by
    have he:AnalyticAt ℝ (fun w:(Pair×ℝ)×ℝ=>(w.1.1,w.2)) ((y,x),0):=
      (analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd
    have hh:=k.smooth.comp_of_eq he rfl
    have ha:AnalyticAt ℝ (fun w:(Pair×ℝ)×ℝ=>(roadP k (w.1.1,w.2),w.1.2)) ((y,x),0):=
      (analyticAt_fst.comp hh).prod (analyticAt_snd.comp analyticAt_fst)
    have hc:AnalyticAt ℝ a.slope y:=Motion.col_reg (a.reg (sky j.side) j.edge.ray j.edge.zero).1 _
    have hq:(roadP k (y,0),x)=y:=by rw [roadP,k.origin];rfl
    exact (hc.comp_of_eq ha hq).neg
  have he:0<deriv (fun t=>heightP k ((y,x),t)) 0:=by
    have hH:(fun t=>heightP k ((y,x),t))= -(fun t=>a.slope (k.path (y,t))):=by
      funext t
      have he:(roadP k (y,t),x)=k.path (y,t):=Prod.ext rfl (sticky k y t).symm
      change -a.slope (roadP k (y,t),x)=_
      rw [he];rfl
    rw [hH];simpa [y] using shifts k j
  obtain ⟨T,hT,hK⟩:=Motion.duration (Motion.spread hv he)
  obtain ⟨U,hU,V,hV,hW⟩:=mem_nhds_prod_iff.mp hK
  refine ⟨T,hT,V,hV,?_⟩
  filter_upwards [hU,k.begins] with v hv he s hs t ht
  let F:=fun r=>heightP k ((v,t),r)
  have hd:∀r∈Icc 0 T,0<deriv F r:=hW (a:=(v,t)) ⟨hv,ht⟩
  have hg:StrictMonoOn F (Icc 0 T):=strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun _ h=>(differentiableAt_of_deriv_ne_zero (hd _ h).ne').continuousAt.continuousWithinAt)
    (fun _ h=>hd _ (interior_subset h))
  have hP:=hg ⟨le_rfl,hT.le⟩ (Ioc_subset_Icc_self hs) hs.1
  simpa [F,heightP,roadP,he] using hP

structure Course (L R T:ℝ) (v:Pair):Prop where
  home:roadP k (v,0)=v.1
  smooth:∀t∈Icc 0 T,ContinuousAt (roadP k) (v,t)
  moves:Soft (disc a v.1) L R v.2→∀t∈Ioc 0 T,Touch 1 false f (roadP k (v,t))→Rig 1 false (param (roadP k (v,t)))
theorem course (j:Tip p m x) (h:Still p m) (hg:Top p):
    ∃L R T,x∈Ioo L R ∧ 0<T ∧ (∀ᶠu in 𝓝 (codeP p),District a L R u) ∧
      ∀ᶠv in 𝓝 (pivot p x), Course (f:=f) k L R T v:=by
  obtain ⟨t,ht,S,hS,hw⟩:=shrink k j
  obtain ⟨L,R,hx,hV,hD⟩:=covers a j h hg hS
  have hh:Tendsto (roadP k) (𝓝 (pivot p x,0)) (𝓝 (codeP p)):=by
    have he:roadP k (pivot p x,0)=codeP p:=congrArg Prod.fst k.origin
    rw [←he];exact k.smooth.continuousAt.fst.tendsto
  obtain ⟨r,hr,hR⟩:=Motion.duration (k.smooth.eventually_analyticAt.and (k.level.and (hh.eventually hD)))
  let T:=min t r
  refine ⟨L,R,T,hx,lt_min ht hr,hD,?_⟩
  filter_upwards [hR,hw,continuousAt_fst.eventually hD,k.begins] with v hr hw hk he
  refine ⟨congrArg Prod.fst he,fun s hs=>(hr _ ⟨hs.1,hs.2.trans (min_le_right _ _)⟩).1.continuousAt.fst,?_⟩
  intro hv s hs hT
  obtain ⟨_,hu,hZ⟩:=hr s ⟨hs.1.le,hs.2.trans (min_le_right _ _)⟩
  apply hZ.sure _ hT
  have hz:disc a (roadP k (v,s)) v.2=0:=by
    have hh:disc a (roadP k (v,s)) (k.path (v,s)).2=0:=hu.trans hv.hit
    rwa [sticky] at hh
  apply falling_grip hv hz (fun _ ht=>(hk.analytic _ ht).differentiableAt) (fun _ ht=>(hZ.analytic _ ht).differentiableAt)
  intro r hU
  change deriv (Δ _ _) r < deriv (Δ _ _) r
  rw [a.slope_eq (hZ.smooth r hU).differentiableAt,a.slope_eq (hk.smooth r hU).differentiableAt]
  exact hw s ⟨hs.1,hs.2.trans (min_le_left _ _)⟩ r (hV hU)

end Close

end Spur
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
