import AscendDuneTentFire261
import AscendDuneDirectionBounds261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {q0 : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} {b : Bool}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}

open Bautin.Sky (Tent res off g)
local notation "δ₀" => Bautin.Sky.dip
namespace Zephyr
variable {p d:Params} {s w:ℝ}

structure Shear (p d:Params) (s w:ℝ) : Prop where
  sun:Sun p
  width:0<w
  speed:w≤s
  q:d.q=p.q
  axis:s*w*d.A=p.A
  offset:s*(1-d.A)=1-p.A
  bend:s^2*d.C=w^2*p.C
  linear:s^2*d.e=w*p.e
  origin:s^2*d.j=p.j+(s/w-1)*g p

namespace Shear
variable (h:Shear p d s w)
include h
theorem pos:0<s:=h.width.trans_le h.speed
theorem tilt:1≤s/w:= (one_le_div h.width).mpr h.speed
theorem k:d.k=p.k:=by simp [Params.k,h.q]
theorem rise:p.C≤d.C:=by
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos h.pos)).mp
  rw [h.bend]
  exact mul_le_mul_of_nonpos_right (pow_le_pow_left₀ h.width.le h.speed 2) h.sun.down.le
theorem day:Sun d:=by
  refine ⟨pos_of_mul_pos_right (h.axis.symm ▸ h.sun.pos) (mul_pos h.pos h.width).le,h.q.symm ▸ h.sun.left,h.q.symm ▸ h.sun.right,?_,?_⟩
  · exact neg_of_mul_neg_right (h.bend.symm ▸ (mul_neg_of_pos_of_neg (sq_pos_of_pos h.width) h.sun.down)) (sq_nonneg s)
  · rw [h.k];exact h.sun.gap.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left h.rise (mul_nonneg (by norm_num) (sub_pos.mpr h.sun.right).le)) _)
theorem pole:s*w*g d=g p:=by
  simp only [g,h.q,←mul_div_assoc,h.axis]
theorem off_eq:s*off d=off p:=by
  simp only [off,h.q,←mul_div_assoc]
  congr 1
  linarith only [h.offset]
theorem dip_eq:s*w*δ₀ d=δ₀ p:=by simp only [Bautin.Sky.dip,h.q,←mul_div_assoc,h.pole]
theorem angle:p.θ≤d.θ:=by unfold Params.θ;rw [h.q,h.k];linarith only [h.rise]
end Shear

end Zephyr
end Chambers.Ascend.Dune
