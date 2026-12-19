import AscendDuneLoomLine261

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

structure Scene (p:Params) (m:Plane) where
  mark:Shelf.Site→Plane
  point:mark (codeP p)=m
  smooth:AnalyticAt ℝ mark (codeP p)
  solved:∀ᶠv in 𝓝 (codeP p),(param v).field.eval (mark v)=0

theorem scene (h:Sun p) (hy:0<m.2) (he:p.field.eval m=0) (hd:0<p.field.det m):Nonempty (Scene p m):=by
  obtain ⟨a,ha,hb,hc,_⟩:=Shelf.branch (v:=codeP p) h.left hy (by simpa) (by simpa)
  exact ⟨⟨_,ha,hb,hc⟩⟩

abbrev Pair:=Shelf.Site×ℝ
def ray:Pair:=(0,1)
namespace Scene
variable (a:Scene p m)
def gap (v:Pair):=Δ (param v.1) (a.mark v.1) v.2
def slope:=col a.gap ray
@[simp] theorem here (r:ℝ):a.gap (codeP p,r)=Δ p m r:=by simp [gap,a.point]
theorem reg (h:Sun p) (hx:HasRay p.field m x) (hz:p.field.eval m=0):
    AnalyticAt ℝ a.gap (codeP p,x) ∧ ∀ᶠv:Pair in 𝓝 (codeP p,x),HasRay (param v.1).field (a.mark v.1) v.2:=by
  have h₀:HasRay (param (codeP p)).field (a.mark (codeP p)) x:=by simpa [a.point]
  have h₁:(param (codeP p)).field.eval (a.mark (codeP p))=0:=by simpa [a.point]
  have hv:AnalyticAt ℝ (fun v:Pair=>(v.2,v.1)) (codeP p,x):=analyticAt_snd.prod analyticAt_fst
  obtain ⟨ha,hT⟩:=regular_ray (Shelf.smooth (v:=codeP p) h.left) a.smooth h₀ h₁
  exact ⟨ha.comp_of_eq hv rfl,hv.continuousAt.eventually hT⟩
theorem slope_eq {v:Pair}(h:DifferentiableAt ℝ a.gap v):
    deriv (Δ (param v.1) (a.mark v.1)) v.2=a.slope v:=
  (h.hasFDerivAt.comp_hasDerivAt_of_eq v.2 ((hasDerivAt_const v.2 v.1).prodMk (hasDerivAt_id' v.2)) rfl).deriv
theorem slope_here (h:AnalyticAt ℝ a.gap (codeP p,x)):deriv (Δ p m) x=a.slope (codeP p,x):=by
  simpa [a.point] using a.slope_eq h.differentiableAt
theorem curvature (h:AnalyticAt ℝ a.gap (codeP p,x)):
    deriv (fun t=>a.slope (codeP p,t)) x=iteratedDeriv 2 (Δ p m) x:=by
  have hc:ContinuousAt (fun t=>(codeP p,t)) x:=continuousAt_const.prodMk continuousAt_id
  have he:(fun t=>a.slope (codeP p,t))=ᶠ[𝓝 x] deriv (Δ p m):=
    (hc.eventually h.eventually_analyticAt).mono (fun _ hh=>(a.slope_here hh).symm)
  rw [he.deriv_eq,show 2=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]

theorem robust {Q:Pair→Prop} (h:Still p m) (ht:p.field.trace m≠0)
    (he:∀x,Cross p m x→∀ᶠv:Pair in 𝓝 (codeP p,x),Q v):
    ∀ᶠw in 𝓝 (codeP p),∀x,Cross (param w) (a.mark w) x→Q (w,x):=by
  apply Filter.mem_iff_ultrafilter.mpr
  intro l hl
  by_contra hn
  change ¬∀ᶠw in (l:Filter Shelf.Site),∀x,Cross (param w) (a.mark w) x→Q (w,x) at hn
  have hh:=Ultrafilter.eventually_not.mpr hn
  push Not at hh
  obtain ⟨r,hr⟩:=hh.choice
  have hg:Tendsto (fun w=>model (param w)) l (𝓝 (model p)):=by
    simpa using ((Shelf.works (v:=codeP p) h.left).tendsto.mono_left hl)
  have hm:Tendsto a.mark l (𝓝 m):=by simpa [a.point] using a.smooth.continuousAt.tendsto.mono_left hl
  obtain ⟨x,hx,hX⟩:=limit_cross hg hm h.toSun h.pure h.safe h.zero h.upper (hr.mono fun _ ht=>ht.1)
  rcases hX with hX|hX
  · exact ht hX.2
  obtain ⟨w,hw,hQ⟩:=(hr.and (((tendsto_id.mono_left hl).prodMk_nhds hx).eventually (he _ hX))).exists
  exact hw.2 hQ
end Scene
end Loom
end Arc
end Arch

end Chambers.Ascend.Dune
