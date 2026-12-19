import SkiesHazelGood261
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

abbrev View:=ℝ×Data
def site (p:Params) (x:ℝ):View:=(x,loadP p)
def radialV:View:=(1,0)
def liftJ:View:=(0,0,0,0,1)
variable {D:View→ℝ}
theorem fitP_reg (p:Params):ContDiff ℝ ⊤ (fun u=>FourCycles.Flow.coefficients (fitP p u).field):=by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [FourCycles.Flow.coefficients,fitP,Basin.form,pack,Params.field] <;>fun_prop
theorem sliceD {q:Data} (h:DifferentiableAt ℝ D (x,q)):HasDerivAt (fun r=>D (r,q)) (col D radialV (x,q)) x:=
  h.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_id' x).prodMk (hasDerivAt_const _ q))
theorem near (h:Vessel p (a (loadP p))) (hp:Area p) (hs:AnalyticAt ℝ a (loadP p))
    (hx:Center p (a (loadP p)) x) {T:Set ℝ} (hT:T∈𝓝 x):
    ∀ᶠw in 𝓝 (loadP p),∀r,Touch (fitP p w) (a w) r→ r∈T:=by
  by_contra hn
  have hf:loadP p∈closure {w|∃r,Touch (fitP p w) (a w) r∧r∉T}:=by
    apply mem_closure_iff_frequently.mpr
    apply (Filter.not_eventually.mp hn).mono
    intro w hw;push Not at hw;exact hw
  obtain ⟨z,hz,hc⟩:=mem_closure_iff_seq_limit.mp hf
  choose r hr hg using hz
  let g:Light:=⟨p,a (loadP p),hp,h.zero,h.pos,h.det,fun n=>fitP p (z n),a∘z,
    (pack_reg (ω:=⊤) p).continuous.continuousAt.tendsto.comp hc,hs.continuousAt.tendsto.comp hc,r,
    fun n=>(hr n).hit,fun n=>(hr n).slope.le⟩
  obtain ⟨φ,hφ,t,he,ht⟩:=g.source_pick h.span.q
  have he:t=x:=by
    rcases he with he|hw
    · exact he.1.trans (hx.1 he.2).symm
    let D:=fun u:View=>δ (fitP p u.2).field (a u.2) u.1
    have hD:AnalyticAt ℝ D (site p t):=(regular_ray (fitP_reg p).contDiffAt.analyticAt hs hw.ray hw.zero).1
    have hz:=ht.prodMk_nhds ((hc.comp hφ.tendsto_atTop).mono_left tail_le)
    have hb:col D radialV (site p t)=0:=by
      refine tendsto_nhds_unique ((col_reg hD radialV).continuousAt.tendsto.comp hz) (tendsto_const_nhds.congr' ?_)
      filter_upwards [hz.eventually hD.eventually_analyticAt] with n hn
      exact (hr (φ n)).slope.symm.trans (sliceD hn.differentiableAt).deriv
    exact (hx.2 _ ⟨h,hw,(sliceD hD.differentiableAt).deriv.trans hb⟩).symm
  rw [he] at ht
  obtain ⟨n,hn⟩:=(ht.eventually hT).exists
  exact hg _ hn
theorem openBand (h:Band (dock v p) p (a (loadP p))) (hc:ContinuousAt a (loadP p))
    (he:∀ᶠq in 𝓝 (loadP p),(fitP p q).field.eval (a q)=0):
    ∀ᶠq in 𝓝 (loadP p),0≤(fitP p q).α→Band (dock v (fitP p q)) (fitP p q) (a q):=by
  have hp:Tendsto (pack p) (𝓝 (loadP p)) (𝓝 (code p)):=(pack_reg (ω:=⊤) p).continuous.tendsto _
  obtain ⟨hL,hl⟩:=dock_ct v h.span.sun
  filter_upwards [hp.eventually h.span.cont,he,hc.snd.eventually_const_lt h.pos,
    hp.eventually (hL.eventually_const_lt h.high),hp.eventually (hl.eventually_lt_const h.prior)] with q hs hz hy hL hl hA
  exact ⟨⟨hs hA,hz,hy⟩,Ash.March.ok (z:=pack p q) v (hs hA).sun,hL,hl⟩
end Chambers.Skies.Median.Haven.Hazel