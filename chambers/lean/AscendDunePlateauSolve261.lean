import AscendDunePlateauHead261
import AscendDuneTwigProbe261
import AscendDuneTwigDetect261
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


namespace Plateau
open Arch.Arc
variable {p:Params} {a b t s:ℝ}
local notation "idx" => FourCycles.One.index
open Arch
open Arch.Knit (Key stem put rail raise Graph)
open FourCycles.Confinement (Signed)
local notation "DN"=>Arch.Knit.D
variable (u:Arch.Twig.Design p) (H:Signed (field (model p)) (vertex p))
  (G:Graph (DN (u.gap H)) (stem p))

def loc (p:Params) (x:ℝ):Key:=((p.q,p.C),p.A,x)
def findRow (p:Params) (u:Key×ℝ):Knit.Row:=((u.1.1,u.1.2.1,p.e+u.2),u.1.2.2)
def equation (p:Params) (Y:Knit.Row→ℝ):=rail Y ∘ findRow p
theorem row_here (p:Params):findRow p (loc p 0,0)=(stem p,0):=by simp [findRow,stem,loc]
theorem coeff:∀ᶠv in 𝓝 (stem p),rail G.Y (v,0)= -2*DN (u.gap H) (Knit.origin v):=by
  filter_upwards [G.coeff] with v hv
  unfold rail;rw [hv];ring
theorem zero_test (hz:Ascend.score p=0):equation p G.Y (loc p 0,0)=0:=by
  unfold equation;rw [Function.comp_apply,row_here,(coeff u H G).self_of_nhds,(u.identity H).self_of_nhds,u.pressure_eq,hz]
  ring
theorem equation_reg:ContDiffAt ℝ 1 (equation p G.Y) (loc p 0,0):=by
  have h:=Knit.rail_reg G.reg
  rw [←row_here p] at h
  exact h.comp (loc p 0,0) (by unfold findRow;fun_prop)
theorem equation_slope (hz:Ascend.score p=0) (ha:p.q*p.A<p.k):
    deriv (fun t=>equation p G.Y (loc p 0,t)) 0<0:=by
  let v:=Knit.tilt (stem p)
  have hd:DifferentiableAt ℝ v 0:=by unfold v Knit.tilt;fun_prop
  have hv:v 0=stem p:=Knit.tilt_zero _
  have hg:0<deriv (Twig.Design.pressure ∘ v) 0:=by
    have he:Twig.Design.pressure ∘ v=(fun t=>Twig.Design.pressure (stem p)+t*(p.k-p.q*p.A)):=by
      funext t
      change Shelf.power p p.A (p.e+t)=Shelf.power p p.A p.e+t*(p.k-p.q*p.A)
      unfold Shelf.power Shelf.red;ring
    rw [he,(((hasDerivAt_id' _).mul_const _).const_add _).deriv,one_mul]
    exact sub_pos.mpr ha
  have hs:=u.slope H hd hv hz hg
  have he:(fun t=>equation p G.Y (loc p 0,t))=ᶠ[𝓝 0](fun t=> -2*DN (u.gap H) (Knit.origin (v t))):=by
    have ht:Tendsto v (𝓝 0) (𝓝 (stem p)):=by rw [←hv];exact hd.continuousAt
    exact ht.eventually (coeff u H G)
  have hx:=(differentiableAt_of_deriv_ne_zero hs.ne').hasDerivAt
  rw [((hx.const_mul (-2)).congr_of_eventuallyEq he).deriv]
  linarith only [hs]

theorem solve {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f:E×ℝ→ℝ} {z:E} {r:ℝ} (hf:ContDiffAt ℝ 1 f (z,r))
    (hz:deriv (fun t=>f (z,t)) r≠0):
    ∃a:E→ℝ,ContDiffAt ℝ 1 a z ∧ a z=r ∧ (∀ᶠw in 𝓝 z,f (w,a w)=f (z,r)) ∧
      ∀ᶠw in 𝓝 (z,r),f w=f (z,r)→a w.1=w.2:=by
  have hc:ContDiffAt ℝ 1 f (z,r):=hf
  have hn:(1:WithTop ℕ∞)≠0:=by simp
  have hd:HasDerivAt (fun t=>f (z,t)) (fderiv ℝ f (z,r) (0,1)) r:=
    (hf.differentiableAt hn).hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_const r z).prodMk (hasDerivAt_id' r))
  have he:=hd.deriv.symm.trans_ne hz
  have hi:(fderiv ℝ f (z,r) ∘L .inr ℝ E ℝ).IsInvertible:=by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ he),?_⟩
    ext
    simp
  exact ⟨_,(hc.contDiffAt_implicitFunction hn hi),hc.implicitFunction_apply_self hn hi,
    hc.eventually_apply_implicitFunction hn hi,
    (hc.eventually_apply_eq_iff_implicitFunction hn hi).mono (fun _ hh=>hh.mp)⟩


end Plateau

end Chambers.Ascend.Dune
