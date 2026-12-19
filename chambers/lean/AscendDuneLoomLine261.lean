import AscendDunePitchEnd261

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

open scoped ContDiff
theorem solve {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f:E×ℝ→ℝ} {z:E} {r:ℝ} (hf:AnalyticAt ℝ f (z,r))
    (hz:deriv (fun t=>f (z,t)) r≠0):
    ∃a:E→ℝ,AnalyticAt ℝ a z ∧ a z=r ∧ (∀ᶠw in 𝓝 z,f (w,a w)=f (z,r)) ∧
      ∀ᶠw in 𝓝 (z,r),f w=f (z,r)→a w.1=w.2:=by
  have hc:ContDiffAt ℝ ω f (z,r):=hf.contDiffAt
  have hn:(ω:WithTop ℕ∞)≠0:=by simp
  have hd:HasDerivAt (fun t=>f (z,t)) (fderiv ℝ f (z,r) (0,1)) r:=
    hf.differentiableAt.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_const r z).prodMk (hasDerivAt_id' r))
  have he:=hd.deriv.symm.trans_ne hz
  have hi:(fderiv ℝ f (z,r) ∘L .inr ℝ E ℝ).IsInvertible:=by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ he),?_⟩
    ext
    simp
  exact ⟨_,(hc.contDiffAt_implicitFunction hn hi).analyticAt,hc.implicitFunction_apply_self hn hi,
    hc.eventually_apply_implicitFunction hn hi,
    (hc.eventually_apply_eq_iff_implicitFunction hn hi).mono (fun _ hh=>hh.mp)⟩

def vertical (u:Shelf.Site) (s:ℝ):=put (key u) (u.2.2.2+s)
def route (D:Shelf.Site→ℝ) (u:Shelf.Site):=put (key u) (D u)
@[simp] theorem key_put (q:Key) (s:ℝ):key (put q s)=q:=rfl
@[simp] theorem vert_zero (u:Shelf.Site):vertical u 0=u:=by simp [vertical]
theorem route_reg (h:AnalyticAt ℝ D u):AnalyticAt ℝ (route D) u:=by
  exact analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod
    (((analyticAt_fst.comp analyticAt_snd).comp analyticAt_snd).prod h))

structure Road (D:Shelf.Site→ℝ) (u:Shelf.Site) where
  inv:Shelf.Site→Shelf.Site
  smooth:AnalyticAt ℝ inv (route D u)
  origin:inv (route D u)=u
  same:∀ᶠv in 𝓝 u,inv (route D v)=v
  value:∀ᶠv in 𝓝 (route D u),D (inv v)=v.2.2.2
  key_eq:∀v,key (inv v)=key v

theorem road (h:AnalyticAt ℝ D u) (hz:deriv (D ∘ vertical u) 0≠0):Nonempty (Road D u):=by
  let v:=route D u
  let f:=fun z:Shelf.Site×ℝ=>put (key z.1) (u.2.2.2+z.2)
  let g:=fun z:Shelf.Site×ℝ=>D (f z)-z.1.2.2.2
  have h₀:f (v,0)=u:=by simp [f,v,route]
  have hg:g (v,0)=0:=by unfold g;rw [h₀];exact sub_self _
  have hf:AnalyticAt ℝ f (v,0):=by
    have hh:ContDiff ℝ ω f:=by unfold f key put;fun_prop
    exact hh.contDiffAt.analyticAt
  have hc:AnalyticAt ℝ g (v,0):=by
    have hi:AnalyticAt ℝ D (f (v,0)):=h₀.symm ▸ h
    exact (hi.comp hf).sub (((analyticAt_snd.comp analyticAt_snd).comp analyticAt_snd).comp analyticAt_fst)
  have hd:deriv (fun t=>g (v,t)) 0≠0:=by
    have he:(fun t=>g (v,t))=(fun t=>(D ∘ vertical u) t-D u):=rfl
    rw [he,deriv_sub_const];exact hz
  obtain ⟨a,ha,he,hl,hr⟩:=solve hc hd
  let j:=fun w:Shelf.Site=>f (w,a w)
  have hi:AnalyticAt ℝ j v:=by
    have hu:AnalyticAt ℝ f (v,a v):=by rw [he];exact hf
    exact hu.comp (f:=fun w=>(w,a w)) (x:=v) (analyticAt_id.prod ha)
  have hs:j v=u:=by unfold j;rw [he,h₀]
  refine ⟨⟨j,hi,hs,?_,?_,fun _=>rfl⟩⟩
  · let b:=fun w:Shelf.Site=>(route D w,w.2.2.2-u.2.2.2)
    have hb:ContinuousAt b u:=(route_reg h).continuousAt.prodMk (continuousAt_snd.snd.snd.sub continuousAt_const)
    have hv:b u=(v,0):=by simp [b,v]
    rw [hg,←hv] at hr
    filter_upwards [hb.eventually hr] with w hw
    have hf:f (b w)=w:=by simp [f,b,route]
    have hg:g (b w)=0:=by unfold g;rw [hf];exact sub_self _
    have he:a (route D w)=w.2.2.2-u.2.2.2:=hw hg
    unfold j;rw [he];exact hf
  rw [hg] at hl
  exact hl.mono (fun _ hh=>sub_eq_zero.mp hh)
end Loom
end Arc
end Arch

end Chambers.Ascend.Dune
