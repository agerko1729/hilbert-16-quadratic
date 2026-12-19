import AscendDuneSpurSolve261
import AscendDuneSpurWing261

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

variable {D:Point→ℝ}{d z e:Point}
structure Frame (D:Point→ℝ) (d z:Point) where
  x:Point→ℝ
  y:Point→ℝ
  x_reg:AnalyticAt ℝ x z
  y_reg:AnalyticAt ℝ y z
  start:∀ᶠv in 𝓝 z,D v=0→slope D v=0→x v=0∧y v=0
  fixed:∀ᶠv in 𝓝 z,let u:=v+x v • d+y v • bias; D u=0∧slope D u=0

theorem frame (h:AnalyticAt ℝ D z) (h₀:D z=0) (h₁:slope D z=0) (hb:0<col D bias z)
    (hk:0<rank D d z):Nonempty (Frame D d z):=by
  obtain ⟨k⟩:=film h h₀ hb d
  have hu:HasDerivAt (fun t=>k.S (z,t)) (rank D d z) 0:=
    (Motion.col_reg h _).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (k.vel h hb) k.at₀.symm
  obtain ⟨X,hX,he,hU,hW⟩:=solve (k.regS h) (hu.deriv.trans_ne hk.ne')
  have hs:k.S (z,0)=0:=by rw [Film.S,Function.comp_apply,k.at₀,h₁]
  rw [hs] at hU hW
  let f:=fun u:Point=>(u,X u)
  have ht:AnalyticAt ℝ f z:=analyticAt_id.prod hX
  have hv:f z=(z,0):=by simp [f,he]
  refine ⟨⟨X,k.lift ∘ f,hX,k.smooth.comp_of_eq ht hv,?_,?_⟩⟩
  · have hx:ContinuousAt (fun v:Point=>(v,(0:ℝ))) z:=by fun_prop
    filter_upwards [k.same,hx.eventually hW] with v hh hP hD hS
    have ht:=hh hD
    have hg:k.atF (v,0)=v:=by simp [Film.atF,Motion.travel,ht]
    have hb:X v=0:=hP (by simp [Film.S,hg,hS])
    exact ⟨hb,by simp [f,hb,ht]⟩
  exact ((ht.continuousAt.eventually (hv.symm ▸ k.hit)).and hU)

namespace Frame
variable (k:Frame D d z)
def pass (u:Point):Point:=u+k.x u • d+k.y u • bias
def rate (u:Point):= -curve D (k.pass u)/rank D d (k.pass u)
def pulse (u:Point):=adj D d (k.pass u)
def vel (u:Point):=rad+k.rate u • k.pulse u
def turn (u:Point):=curve D (k.pass u)
theorem begins (h:D z=0) (h':slope D z=0):k.pass z=z:=by
  obtain ⟨ha,hb⟩:=k.start.self_of_nhds h h'
  simp [pass,ha,hb]
theorem smooth:AnalyticAt ℝ k.pass z:=
  (analyticAt_id.add (k.x_reg.smul analyticAt_const)).add (k.y_reg.smul analyticAt_const)
theorem derivative {g:ℝ→Point} (h:AnalyticAt ℝ D (k.pass e))
    (hX:DifferentiableAt ℝ k.x e) (hY:DifferentiableAt ℝ k.y e)
    (hf:∀ᶠu in 𝓝 e,D (k.pass u)=0∧slope D (k.pass u)=0)
    (hb:0<col D bias (k.pass e)) (hk:0<rank D d (k.pass e))
    (ht:HasDerivAt g rad t) (he:g t=e):
    HasDerivAt (k.x ∘ g) (k.rate e) t ∧ HasDerivAt (k.pass ∘ g) (k.vel e) t:=by
  subst e
  let a:=col k.x rad (g t)
  let b:=col k.y rad (g t)
  let r:=k.pass (g t)
  let c:=rad+a • d+b • bias
  have hd:HasDerivAt (k.x ∘ g) a t:=hX.hasFDerivAt.comp_hasDerivAt t ht
  have hy:HasDerivAt (k.y ∘ g) b t:=hY.hasFDerivAt.comp_hasDerivAt t ht
  have hw:HasDerivAt (k.pass ∘ g) c t:=(ht.fun_add (hd.smul_const d)).fun_add (hy.smul_const bias)
  have hp {u:Point→ℝ} (h:DifferentiableAt ℝ u r) (he:∀ᶠy in 𝓝 (g t),u (k.pass y)=0):col u c r=0:=
    (h.hasFDerivAt.comp_hasDerivAt t hw).unique
      ((hasDerivAt_const ..).congr_of_eventuallyEq (ht.continuousAt.eventually he))
  have hv:col D rad r=0:=hf.self_of_nhds.2
  have hh:=hp h.differentiableAt (hf.mono fun _ hu=>hu.1)
  have hh':=hp (Motion.col_reg h rad).differentiableAt (hf.mono fun _ hu=>hu.2)
  have ha:b= -(a*(col D d r/col D bias r)):=by
    rw [←mul_div_assoc,←neg_div]
    apply (eq_div_iff hb.ne').mpr
    simp only [c,col,map_add,map_smul,smul_eq_mul] at hh
    change col D rad r+a*col D d r+b*col D bias r=0 at hh
    linarith only [hh,hv]
  have he:c=rad+a • k.pulse (g t):=by simp [c,ha,pulse,adj,smul_smul,sub_eq_add_neg,add_assoc,r]
  have hq:a=k.rate (g t):=by
    apply (eq_div_iff hk.ne').mpr
    rw [he] at hh'
    simp only [col,map_add,map_smul,smul_eq_mul] at hh'
    change curve D r+a*rank D d r=0 at hh'
    linarith only [hh']
  exact ⟨hd.congr_deriv hq,hw.congr_deriv (by rw [he,hq];rfl)⟩
end Frame

end Spur
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
