import SkiesJuniperRelease261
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

def Center (p:Params) (m:Plane) (x:ℝ):=(p.field.trace m=0→x=0)∧∀t,Touch p m t→x=t
theorem strong_center (h:Touch p m x) (ht:p.field.trace m<0):Center p m x:=
  ⟨fun e=>(ht.ne e).elim,fun _ hu=>h.unique ht hu⟩
theorem weak_center (h:Mark p) (hg:grade p=0):Center p (vertex p) 0:=
  ⟨fun _=>rfl,fun _ hu=>((hu.soft h.weak).2.2.ne' hg).elim⟩
theorem near (h:Vessel p (a (base p))) (hp:Area p) (hc:ContinuousAt a (base p))
    (hx:Center p (a (base p)) x) {T:Set ℝ} (hT:T∈𝓝 x):
    ∀ᶠw in 𝓝 (base p),∀r,Touch (fit p w) (a w) r→ r∈T:=by
  by_contra hn
  have hf:base p∈closure {w|∃r,Touch (fit p w) (a w) r∧r∉T}:=by
    apply mem_closure_iff_frequently.mpr
    apply (Filter.not_eventually.mp hn).mono
    intro w hw;push Not at hw;exact hw
  obtain ⟨z,hz,hc'⟩:=mem_closure_iff_seq_limit.mp hf
  choose r hr hg using hz
  let g:Holly.Drift p (a (base p)):=⟨h,hp,z,a∘z,r,hr,hc',hc.tendsto.comp hc'⟩
  obtain ⟨t,hg',φ,hφ,ht⟩:=g.pick
  have he:t=x:=hg'.elim (fun e=>e.1.trans (hx.1 e.2).symm) (fun e=>(hx.2 _ e).symm)
  rw [he] at ht
  obtain ⟨n,hn⟩:=(ht.eventually hT).exists
  exact hg _ hn
theorem openBand (h:Band v p (a (base p))) (hc:ContinuousAt a (base p))
    (he:∀ᶠq in 𝓝 (base p),(fit p q).field.eval (a q)=0):
    ∀ᶠq in 𝓝 (base p),0≤(fit p q).α→Band v (fit p q) (a q):=by
  have hp:Tendsto (fun q=>code (fit p q)) (𝓝 (base p)) (𝓝 (code p)):=tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [hp.eventually h.span.cont,he,hc.snd.eventually_const_lt h.pos,
    hp.eventually (v.L_cont.continuousAt.eventually_const_lt h.high)] with q hs hz hy hL hA
  exact ⟨⟨hs hA,hz,hy⟩,h.go,hL,h.prior⟩
end Chambers.Skies.Median.Haven.Willow