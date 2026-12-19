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

variable (j:Tip p m x) (k:Thread p m) {i:ℝ}
theorem pressure_eq (s:ℝ): (adj k.val (tiltD p s) (loc p x)).2=
    (p.direction.A,p.direction.e+s,p.direction.j-b₀ p+earns k.val p x s):=by
  simp [adj,tiltD,shear,Joint.pure,bias,earns]
namespace Tip
include j
theorem earns_anti:StrictAnti (earns k.val p x):=by
  have hg:0<col k.val shear (loc p x):=k.push (sky j.side) j.edge j.flat (Load.light _ 1 0 (by simp))
  intro a b h
  unfold earns
  apply sub_lt_sub_left
  apply (div_lt_div_iff_of_pos_right (j.light k)).mpr
  simp only [tiltD,col,map_add,map_smul,smul_eq_mul]
  exact add_lt_add_right (mul_lt_mul_of_pos_right h hg) _

theorem opens (u:Flight p.flipped) {b:ℝ}
    (hS:p.A*(i*b)<min 0 (-κ p*p.q^2*i)) (hG:0< i*earns k.val p x b):
    Wall.Opens p (i • (adj k.val (tiltD p b) (loc p x)).2):=by
  let d:=i • (adj k.val (tiltD p b) (loc p x)).2
  have hd:d=(i*p.direction.A,i*(p.direction.e+b),i*(p.direction.j-b₀ p+earns k.val p x b)):=by
    unfold d;rw [pressure_eq];rfl
  have he:Wall.pace p d=i:=by rw [Wall.pace,hd];exact mul_div_cancel_right₀ _ j.grow.ne'
  have hb:ChamberMixed.Box p:=(Wall.force j.side (j.toRed.box j.side j.beta.le).choose_spec u j.toRed).1
  refine ⟨hb.qpos,j.grow,Wall.negative_rate j.side j.toRed,?_,?_⟩
  · change 0<Wall.cost p d
    rw [Wall.cost,Wall.liftE,he,hd]
    linarith only [hS]
  change 0<Wall.liftJ p d
  rw [Wall.liftJ,he,hd]
  linarith only [hG]

theorem unlock (u:Flight p.flipped) (hi:i=1 ∨ i= -1):
    ∃b,Free k.val p x b ∧ Wall.Opens p (i • (adj k.val (tiltD p b) (loc p x)).2):=by
  obtain ⟨B,hB,he,hF⟩:=j.split k u
  have hκ:0≤ -κ p*p.q^2:=mul_nonneg (neg_pos.mpr (Wall.negative_rate j.side j.toRed)).le (sq_nonneg _)
  have hP:0<B:=pos_of_mul_pos_right (hκ.trans_lt hB) j.side.pos.le
  rcases hi with rfl|rfl
  · obtain ⟨b,hb,h₀⟩:=(eventually_mem_nhdsWithin.and ((j.wiggle k).filter_mono
      (show 𝓝[<] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))).exists
    have hG:=j.earns_anti k (hb.trans hP)
    rw [he] at hG
    refine ⟨b,h₀,j.opens k u ?_ (by simpa using hG)⟩
    rw [one_mul,mul_one,min_eq_left hκ]
    exact mul_neg_of_pos_of_neg j.side.pos hb
  have hu:Continuous (fun b=>Joint.diffAt p k.val (tiltD p b) x):=by
    unfold Joint.diffAt tiltD col Motion.Q;fun_prop
  obtain ⟨b,hb,h₀⟩:=(eventually_mem_nhdsWithin.and ((hu.continuousAt.eventually_mem (Ioi_mem_nhds hF)).filter_mono
    (show 𝓝[>] B≤𝓝 B from nhdsWithin_le_nhds))).exists
  have hG:=j.earns_anti k hb
  rw [he] at hG
  refine ⟨b,h₀,j.opens k u ?_ (by simpa using hG)⟩
  rw [neg_one_mul,mul_neg_one,min_eq_right (neg_nonpos.mpr hκ)]
  linarith only [hB,mul_lt_mul_of_pos_left hb j.side.pos]
end Tip

end Spur
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
