import ZephyrSlopeRidgeLeft261
import ZephyrSlopeRidgeCost261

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
namespace Zephyr.Slope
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
variable {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}
open FourCycles Confinement Restoration One.Stable
open Load (Thread)
open Arch.Arc
open Motion (col Q)
open Joint (loc)
open Dune.Course (integral)
variable {L R:ℝ} {σ:Plane} {V:ℝ→ℝ}

namespace Ridge
open Joint (Maps)
variable {J:Maps} {D:Point→ℝ} {β:Point} {z:ℝ} 
open Arch.Arc.Loom (Scene)
open Stream.Rill (wind crosswind pt)
def pay (a:Scene p m) (x s:ℝ):=(col a.thread.val (Joint.pivot p 0) (loc p x)-s*col a.thread.val shear (loc p x))/
  col a.thread.val bias (loc p x)
theorem priceD (a:Scene p m) (hx:Cross p m x) (hp:Sun p) (he:deriv (Δ p m) x=0):
    0<col a.thread.val bias (loc p x):=a.thread.push hp hx he (Load.light _ 0 1 (by simp))
theorem pays (a:Scene p m) (hx:Cross p m x) (w:Sun p) (he:deriv (Δ p m) x=0) (s t:ℝ):
    fderiv ℝ a.gap (pt p x) (crosswind p (wind p s (-t)),0)=(pay a x s-t)*col a.thread.val bias (loc p x):=by
  have hp:=priceD a hx w he
  rw [Stream.Rill.impulse _ w hx,Braid.speed_eq w,sub_mul,pay,div_mul_cancel₀ _ hp.ne']
  simp only [Braid.push,col,map_sub,map_smul,smul_eq_mul]
theorem earn (a:Scene p m) (hx:Cross p m x) (w:Peak p) (he:deriv (Δ p m) x=0):0<pay a x 0:=by
  obtain ⟨J,hJ,h₀,hr⟩:=Braid.prepare a.thread w.toSun hx he
  unfold pay;rw [zero_mul,sub_zero]
  exact div_pos (Braid.credit hJ w.toSun rfl h₀ hr w.scale_pos) (priceD a hx w.toSun he)
theorem profit (a:Scene p m) (hx:Cross p m x) (w:Bar p z) (he:deriv (Δ p m) x=0):
    κ p*localCost p z<pay a x 0:=by
  obtain ⟨J,hJ,h₀,hr⟩:=Braid.prepare a.thread w.toSun hx he
  have hv:0<col a.thread.val (Braid.forceDir p (localCost p z,0)) (loc p x):=by
    apply Braid.pressure_pos (U:=fun y=> -ratio p z*y) hJ w.toSun rfl h₀ hr w.toPeak.scale_pos
    intro t ht
    exact ⟨by fun_prop,cheap w _ (hJ.upper _ ht) (left w hJ rfl h₀ ht)⟩
  unfold pay;rw [zero_mul,sub_zero,lt_div_iff₀ (priceD a hx w.toSun he)]
  simpa [Braid.force_eq,Braid.push,col,map_sub,map_smul,smul_eq_mul] using hv
theorem test (w:Bar p z):Stream.Rill.H p*Stream.Rill.tip p (-z)≤κ p*localCost p z:=by
  have he:Stream.Rill.H p*Stream.Rill.tip p (-z)=κ p*(localCost p z-(ratio p z)^2):=by
    have ha:=w.pos
    have hz:=w.zpos
    unfold Stream.Rill.H Stream.Rill.tip κ localCost ratio
    simp only [sub_neg_eq_add]
    field_simp;ring
  rw [he];exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) w.toPeak.scale_pos.le
end Ridge
end Zephyr.Slope
end Chambers.Ascend.Dune
