import AscendDuneSpurPass261
import AscendDuneSpurLock261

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

variable {i l:ℝ}
namespace Wheel
open Spur.Frame (ray₀ rayD)
local notation "go" => Frame.ray

abbrev Sheet (a:Scene p m) (x l:ℝ):=Frame a.thread.val (tiltD p l) (loc p x)
variable (k:Sheet a x l) {u:Point}
def paramP (u:Point):=fit p (k.pass u).2
def center (u:Point):=a.thread.mark (k.pass u).2
def vec (i:ℝ) (u:Point):=i • (k.pulse u).2
def Permit (p:Params) (d:Base):Prop:=¬circuit (model p) ∨ (¬Nonempty (Flight p) ∧ Wall.Opens p d)
structure Is (u:Point):Prop extends Red (paramP k u) (center k u) u.1 where
  side:LargerSide (paramP k u)
  beta:0<(paramP k u).β
  flat:deriv (Δ (paramP k u) (center k u)) u.1=0
  second:iteratedDeriv 2 (Δ (paramP k u) (center k u)) u.1=k.turn u
  step:k.Step u
theorem radius (u:Point):(k.pass u).1=u.1:=by simp [Frame.pass,tiltD,Joint.pure,bias,shear]
theorem first (u:Point):(k.pulse u).2.1=p.direction.A:=by simp [Frame.pulse,adj,tiltD,Joint.pure,bias,shear]
theorem height (u:Point):(paramP k u).A=u.2.1+k.x u*p.direction.A:=by
  simp [paramP,fit,Frame.pass,tiltD,Joint.pure,bias,shear]
theorem high (u:Point):(paramP k u).e=u.2.2.1+k.x u*(p.direction.e+l):=by
  simp [paramP,fit,Frame.pass,tiltD,Joint.pure,bias,shear]
theorem rank_pos (j:Tip p m x) (h:Free a.thread.val p x l):0<rank a.thread.val (tiltD p l) (loc p x):=
  pos_of_mul_pos_left ((rank_eq (j.reg _) (j.light _)).trans_gt h) (j.light _).le
theorem exists_wheel (j:Tip p m x) (h:Free a.thread.val p x l):Nonempty (Sheet a x l):=
  frame (j.reg _) (j.value _) (j.one _) (j.light _) (rank_pos j h)
theorem same (j:Tip p m x):k.pass (loc p x)=loc p x:=k.begins (j.value _) (j.one _)
theorem tends (j:Tip p m x):Tendsto k.pass (𝓝 (loc p x)) (𝓝 (loc p x)):=by
  simpa [same k j] using k.smooth.continuousAt.tendsto
theorem orig (j:Tip p m x):k.turn (loc p x)=0:=by rw [Frame.turn,same k j,j.two]
set_option maxHeartbeats 1800000 in
theorem valid (j:Tip p m x) (h:Free a.thread.val p x l):∀ᶠu in 𝓝 (loc p x),Is k u:=by
  let f:=fun v:Point=>(map p v.2,v.1)
  have hi:Tendsto f (𝓝 (loc p x)) (𝓝 (codeP p,x)):=
    (((map_reg p _).continuousAt.comp continuousAt_snd).prodMk continuousAt_fst).tendsto
  filter_upwards [k.step (j.reg _) (j.value _) (j.one _) (j.two _) (j.three _) (j.light _) (rank_pos j h),
    (hi.comp (tends k j)).eventually (a.nearby j.toRed j.side j.beta)] with u hu hv
  have hx:a.gap (f (k.pass u))=0:=(a.thread_eq _).symm.trans hu.hit
  obtain ⟨hw,hb,ht,hX⟩:=hv
  specialize hX hx
  simp only [Function.comp_apply,f,map,Shelf.recover,radius k] at hw hb ht hX
  have hd:deriv (Δ (paramP k u) (center k u)) u.1=0:=by
    have hD:deriv (Δ (paramP k u) (center k u)) (k.pass u).1=0:=
      (slopeD (D:=a.thread.val) (z:=k.pass u) hu.smooth.differentiableAt).trans hu.flat
    rwa [radius k] at hD
  refine ⟨⟨hX,hd.ge,ht⟩,hw,hb,hd,?_,hu⟩
  have hh:iteratedDeriv 2 (Δ (paramP k u) (center k u)) (k.pass u).1=k.turn u:=curveD (D:=a.thread.val) (z:=k.pass u) hu.smooth
  rwa [radius k] at hh

theorem bent (h:Is k u) (ht:k.turn u≠0):Bend (paramP k u) (center k u) u.1:=
  ⟨h.toRed,h.side,h.beta,h.flat,h.second.trans_ne ht⟩
theorem tip (h:Is k u) (ht:k.turn u=0):Tip (paramP k u) (center k u) u.1:=
  ⟨h.toRed,h.side,h.beta,h.flat,h.second.trans ht⟩
end Wheel

end Spur
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
