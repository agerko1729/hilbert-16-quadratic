import AscendDuneLoomSlide261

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
variable {a:Scene p m} {k:Fold a x} (r:Road k.value (codeP p))
variable {i b:ℝ} {z:Base×ℝ}
local notation "bp"=>Ascend.base
open Shelf (forcing label scale offset)

def velocity (i b:ℝ) (z:Base×ℝ):Base:=fderiv ℝ (action r i b) z (0,1)
theorem vel (hz:DifferentiableAt ℝ (action r i b) z):
    HasDerivAt (fun t=>action r i b (z.1,t)) (velocity r i b z) z.2:=
  hz.hasFDerivAt.comp_hasDerivAt_of_eq z.2 ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)) rfl
theorem vel_reg (h:Bend p m x):ContinuousAt (velocity r i b) (bp p,0):=
  (((act_reg r h).contDiffAt (n:=1)).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const

theorem tends (h:Bend p m x):Tendsto (routeP r i b) (𝓝 (bp p,0)) (𝓝 (codeP p)):=by
  simpa only [initial r h] using (smooth r (i:=i) (b:=b) h).continuousAt.tendsto
theorem acts (h:Bend p m x):action r i b (bp p,0)=bp p:=by simp [action,initial r h]
theorem movement (h:Bend p m x):Tendsto (action r i b) (𝓝 (bp p,0)) (𝓝 (bp p)):=by
  simpa only [acts r h] using (act_reg r (i:=i) (b:=b) h).continuousAt.tendsto
theorem flat (h:Bend p m x):∀ᶠz in 𝓝 (bp p,0),k.value (routeP r i b z)=0:=by
  have ht:=r.value
  have hQ:drift p i b (bp p,0)=route k.value (codeP p):=restart (bp p) (k.zero h)
  rw [←hQ] at ht
  exact (reg h).continuousAt.eventually ht
theorem bends (h:Bend p m x):∀ᶠz in 𝓝 (bp p,0),Bend (pointP r i b z) (spot r i b z) (heightP r i b z):=by
  filter_upwards [(tends r h).eventually (k.nearby h),flat r h] with z hB hV
  rw [realize]
  exact hB hV

theorem vel_A (hz:DifferentiableAt ℝ (action r i b) z):(velocity r i b z).1=i:=by
  have ha:HasDerivAt (fun t=>(pointP r i b (z.1,t)).A) (velocity r i b z).1 z.2:=(vel r hz).fst
  simp only [rises] at ha
  exact ha.unique ((((hasDerivAt_id' z.2).const_mul i).const_add z.1.1).congr_deriv (mul_one _))
theorem vel_e (hz:DifferentiableAt ℝ (action r i b) z) (w:LargerSide (pointP r i b z))
    (hv:0<room (pointP r i b z) (pointP r i b z).A) (hw:0<(pointP r i b z).direction.A):
    (velocity r i b z).2.1=i/(pointP r i b z).direction.A*(pointP r i b z).direction.e+
      b*Shelf.scale (pointP r i b z) (pointP r i b z).A:=by
  let q:=pointP r i b z
  let f:=fun t:ℝ=>z.1.1+i*t
  let g:=fun t:ℝ=>label (fit p z.1)+b*t
  have he:f z.2=q.A:=(rises r z).symm
  have hq:g z.2=label q:=(moved r z).symm
  have ha:HasDerivAt (fun t=>(pointP r i b (z.1,t)).e) (velocity r i b z).2.1 z.2:=(vel r hz).snd.fst
  simp only [adjusted] at ha
  change HasDerivAt (fun t=>forcing q (f t) (g t)) _ _ at ha
  have hf:HasDerivAt f i z.2:=((((hasDerivAt_id' z.2).const_mul i).const_add _).congr_deriv (mul_one _))
  have hg:HasDerivAt g b z.2:=((((hasDerivAt_id' z.2).const_mul b).const_add _).congr_deriv (mul_one _))
  have hs:HasDerivAt (Shelf.scale q) (-Shelf.scale q q.A/room q q.A) (f z.2):=by rw [he];exact Shelf.scaleD w hv
  have hK:=ha.unique (((hf.const_sub 1).const_mul (Shelf.offset q)).fun_add (hg.fun_mul (hs.comp _ hf)))
  simp only [Function.comp_apply,he,hq] at hK
  change _=i/q.direction.A*q.direction.e+b*Shelf.scale q q.A
  rw [hK,Shelf.slope_eq (p:=q) w hv]
  unfold label
  have ht:0<q.direction.A:=hw
  have hA:=Shelf.scale_pos q q.A
  field_simp;ring
end Loom
end Arc
end Arch

end Chambers.Ascend.Dune
