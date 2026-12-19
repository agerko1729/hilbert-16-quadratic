import AscendDuneLoomRun261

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

structure Tip (p:Params) (m:Plane) (x:ℝ):Prop extends Red p m x where
  side:LargerSide p
  beta:0<p.β
  flat:deriv (Δ p m) x=0
  second:iteratedDeriv 2 (Δ p m) x=0

variable (j:Tip p m x)
def slope (D:Point→ℝ):=col D rad
def curve (D:Point→ℝ):=slope (slope D)
def adj (D:Point→ℝ) (d z:Point):Point:=d-(col D d z/col D bias z) • bias
variable {D:Point→ℝ}{d z:Point}
theorem crossCol (h:AnalyticAt ℝ D z) (v w:Point):col (col D v) w z=Motion.Q D z w v:=by
  let g:=fun t:ℝ=>z+t • w
  have hg:HasDerivAt g w 0:=by simpa [g] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add z
  have he:g 0=z:=by simp [g]
  exact ((Motion.col_reg h _).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hg he.symm).unique
    (Motion.col_D h hg he)

theorem slopeD (h:DifferentiableAt ℝ D z):deriv (fun t=>D (t,z.2)) z.1=slope D z:=
  (h.hasFDerivAt.comp_hasDerivAt_of_eq z.1 ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)) rfl).deriv
theorem curveD (h:AnalyticAt ℝ D z):iteratedDeriv 2 (fun t=>D (t,z.2)) z.1=curve D z:=by
  have hc:ContinuousAt (fun t=>(t,z.2)) z.1:=continuousAt_id.prodMk continuousAt_const
  have he:(fun t=>slope D (t,z.2))=ᶠ[𝓝 z.1] deriv (fun t=>D (t,z.2)):=
    (hc.eventually h.eventually_analyticAt).mono (fun _ ht=>(slopeD ht.differentiableAt).symm)
  rw [show 2=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,←he.deriv_eq]
  exact slopeD (Motion.col_reg h _).differentiableAt
theorem curveD' (h:AnalyticAt ℝ D z):iteratedDeriv 3 (fun t=>D (t,z.2)) z.1=slope (curve D) z:=by
  have hc:ContinuousAt (fun t=>(t,z.2)) z.1:=continuousAt_id.prodMk continuousAt_const
  have he:(fun t=>curve D (t,z.2))=ᶠ[𝓝 z.1] iteratedDeriv 2 (fun t=>D (t,z.2)):=
    (hc.eventually h.eventually_analyticAt).mono (fun _ ht=>(curveD ht).symm)
  rw [show 3=2+1 from rfl,iteratedDeriv_succ,←he.deriv_eq]
  exact slopeD (Motion.col_reg (Motion.col_reg h _) _).differentiableAt

namespace Tip
include j
theorem third:iteratedDeriv 3 (Δ p m) x<0:=by
  exact larger_cubic (L:=0) (R:=x+1) j.side j.hot (enclosed_good j.edge.surrounds j.edge.zero)
    j.edge.pos j.edge.ray ⟨⟨⟨⟨j.edge.ray.pos,lt_add_one x⟩,sub_eq_zero.mpr j.edge.fix⟩,j.flat⟩,j.second⟩
theorem grow:0<p.direction.A:=Y_wide_first (j.toRed.box j.side j.beta.le).choose_spec
theorem spot:Nonempty (Scene p m):=
  scene (sky j.side) j.edge.pos j.edge.zero (good_det (enclosed_good j.edge.surrounds j.edge.zero))

variable (k:Thread p m)
theorem reg:AnalyticAt ℝ k.val (atp p x):=(k.reg j.edge.ray j.edge.zero).1
theorem value:k.val (atp p x)=0:=by rw [loc,k.here];exact sub_eq_zero.mpr j.edge.fix
theorem light:0<col k.val bias (atp p x):=k.push (sky j.side) j.edge j.flat (Load.light _ 0 1 (by simp))
theorem one:slope k.val (atp p x)=0:=by
  rw [←slopeD (j.reg k).differentiableAt];simpa [loc,k.here] using j.flat
theorem two:curve k.val (atp p x)=0:=by
  rw [←curveD (j.reg k)];simpa [loc,k.here] using j.second
theorem three:slope (curve k.val) (atp p x)<0:=by
  rw [←curveD' (j.reg k)];simpa [loc,k.here] using j.third
theorem improve:0<Joint.diffAt p k.val (Joint.pure p) x:=by
  apply improving j.toRed j.side (j.toRed.box j.side j.beta.le).choose_spec (j.one k)
  rw [←crossCol (j.reg k)];exact j.two k
end Tip

end Spur
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
