import AscendDuneSplashBump261
import AscendDuneSplashTravel261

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

namespace Boom
open Ends (Border)
local notation "bp"=>Ascend.base
variable {L R i:ℝ}

namespace Splash
open Course (signal precedes)
open Bautin.Sky.Flight (wing)
variable {u:Flight p} {d:Base} {v:Base}

structure Up (p:Params):Prop extends Rest p where
  angle:p.θ<0
  score:Ascend.score p=0
  short:Focused.strength p<5
theorem Up.focus (h:Up p):Focused p:=⟨Arch.rest h.toRest h.angle,h.positive⟩
theorem Up.side (h:Up p):LargerSide p:=h.toSun.large h.angle
theorem Up.grade (h:Up p):Shelf.grade p=0:=(Shelf.grade_eq h.focus).trans h.score
theorem Up.flat (h:Up p):Hopf.first (model p) (vertex p)=0:=(Shelf.grade_zero h.focus).mp h.grade
theorem Up.tall (h:Up p):idx p<p.A:=Arch.tall h.toSun h.angle h.away h.score.ge
theorem Up.span (h:Up p):p.A<largeRadius p:=by
  rw [radius h.toSun,lt_div_iff₀ h.toSun.bank]
  have hs:=h.short;unfold Focused.strength at hs;linarith only [hs]
theorem Up.high (h:Up p):1/3<p.q:=by
  have he:=h.tall.trans h.span
  rw [radius h.toSun,FourCycles.One.index,div_lt_div_iff₀ h.left h.toSun.bank] at he
  unfold Params.k at he;linarith only [he]
theorem Up.rangeA (h:Up p):p.A<port p:=h.span.trans (hierarchy h.toSun h.high).2
theorem Up.clear (h:Up p) (hx:x≤p.A):0<room p x:=by
  rw [room_id h.toSun];exact mul_pos h.k_pos (sub_pos.mpr (hx.trans_lt h.rangeA))
theorem Up.K (h:Up p):κ p=0:=by unfold κ;rw [h.toRest.flat];simp
theorem Up.wind (h:Up p):Course.wind p=Bautin.Sky.Press.V p:=by simp [Course.wind,h.K]

def step (p:Params) (k:ℝ):Base:=(-1:ℝ) • Course.wind p+(0,-2*k*p.A,k*p.A^2)
theorem Up.front (h:Up p) (hk:0<k) (u:Flight p):Press u k (step p k):=by
  let l:=Course.tail u h.side
  apply bump (Wall.expand l (-1)) h.pos hk
  intro y hy
  unfold step
  rw [Wall.adds,Wall.expand_act,Course.tail_act u h.side hy]
  simp only [Course.rem,h.K,zero_mul,zero_div,zero_add]
  exact le_of_eq (by ring)
theorem Up.back (h:Up p) (hk:0<k) (u:Flight p.flipped):
    Press u (p.A^2*k) (turned p (step p k)):=by
  let l:=Course.rear u h.side
  refine ⟨Wall.expand l (-1),p.A^2*k,mul_pos (sq_pos_of_pos h.pos) hk,fun y hy=>?_⟩
  have he:turned p (step p k)=(-1:ℝ) • turned p (Course.wind p)+(0,2*k*p.A^2,k*p.A^2):=by
    unfold turned step;ext <;> dsimp <;> ring
  rw [he,Wall.adds,Wall.expand_act,Course.rear_act u h.side hy]
  unfold Course.response Bautin.Sky.Pull.square
  rw [h.K]
  exact le_of_eq (by ring)
theorem Up.F (h:Up p):0<p.direction.A:=Shelf.advance h.side (h.clear le_rfl)
theorem inclined (h:Destination f p):Up p:=
  ⟨h.rest,h.side.theta,(Shelf.grade_eq h.focus).symm.trans ((Shelf.grade_zero h.focus).mpr h.flat),h.short₅⟩
end Splash

end Boom
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
