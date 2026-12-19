import AscendDuneLoomJoint261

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

namespace Wall
open Bautin.Sky (slope first_sign dual_rail first_weight res_expand)

variable {a:ℝ} {s:ℝ→Plane} {u:Flight p}
local notation "pole" => Bautin.Sky.dip
local notation "N" => Bautin.Sky.slope

open Joint (Maps)
variable {J:Maps} {D:Point→ℝ} {β:Point}

variable {d:Base} {F:ℝ→Params} {r:ℝ}

def expand (l:Lift u) (r:ℝ):Lift u where
  f y:=r*l.f y
  g y:=r*l.g y
  slope _ hy:=((l.slope _ hy).const_mul _).congr_deriv (by ring)
  bounded:=by
    obtain ⟨B,hB⟩:=l.bounded
    refine ⟨|r| *B,fun y hy=>?_⟩
    have hh(z:ℝ)(h:|(1+y)*z|≤B):|(1+y)*(r*z)|≤|r| *B:=by
      rw [mul_left_comm,abs_mul];exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
    exact ⟨hh _ (hB _ hy).1,hh _ (hB _ hy).2⟩
theorem expand_act (l:Lift u) (r:ℝ) (d:Base) (y:ℝ): (expand l r).act (r • d) y=r*l.act d y:=by
  simp only [Lift.act,Course.signal,expand,RV,QV];dsimp;ring
theorem adds (l:Lift u) (d:Base) (a b y:ℝ):l.act (d+(0,a,b)) y=l.act d y+a*y+b:=by
  simp only [Lift.act,Course.signal,RV,QV];dsimp;ring

def pace (p:Params) (d:Base):=d.1/p.direction.A
def liftE (p:Params) (d:Base):=d.2.1-pace p d*p.direction.e
def liftJ (p:Params) (d:Base):=d.2.2-pace p d*(p.direction.j-b₀ p)
def cost (p:Params) (d:Base):=min 0 (-κ p*p.q^2*pace p d)-p.A*liftE p d
structure Opens (p:Params) (d:Base):Prop where
  high:1/2<p.q
  first:0<p.direction.A
  rate:κ p<0
  slope:0<cost p d
  gain:0<liftJ p d

theorem pressed (v:Flight p.flipped) (w:LargerSide p) (h:Opens p d):
    ∃l:Lift v,∃a>0,∀y,0<y→ a*(1+y)≤l.act (turned p d) y:=by
  let r:=pace p d
  have hA:r*p.direction.A=d.1:=div_mul_cancel₀ _ h.first.ne'
  have hh:turned p d=r • turned p (Course.wind p)+(0,κ p*p.k*r-p.A*liftE p d,liftJ p d):=by
    simp only [turned,Course.wind,Bautin.Sky.Press.V,liftE,liftJ,show pace p d=r from rfl,←hA]
    have hv:=w.pos
    ext <;> dsimp <;> field_simp <;> ring
  refine ⟨expand (Course.rear v w) r,min (liftJ p d) (cost p d),lt_min h.gain h.slope,fun y hy=>?_⟩
  rw [hh,adds,expand_act,Course.rear_act v w hy]
  have hv:0≤1/(1+y):=by positivity
  have hu:1/(1+y)≤1:=(div_le_one (by positivity)).mpr (by linarith)
  have he:0≤p.q^2-(p.q-1/(1+y))^2:=by
    nlinarith only [mul_nonneg hv (show 0≤2*p.q-1/(1+y) by linarith only [hu,h.high])]
  have hz:0< -κ p:=neg_pos.mpr h.rate
  let B:= -κ p*(p.q^2-(p.q-1/(1+y))^2)
  have hB:0≤B:=mul_nonneg hz.le he
  have hK:B≤ -κ p*p.q^2:=mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hz.le
  have hR:min 0 (-κ p*p.q^2*r)≤B*r:=by
    rcases le_total 0 r with h|h
    · exact (min_le_left _ _).trans (mul_nonneg hB h)
    exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hK h)
  have ht:cost p d≤B*r-p.A*liftE p d:=sub_le_sub_right hR _
  have hd:=mul_le_mul_of_nonneg_right ((min_le_right (liftJ p d) _).trans ht) hy.le
  unfold B at hd
  unfold Course.response Bautin.Sky.Pull.square
  linarith only [hd,min_le_left (liftJ p d) (cost p d)]
end Wall
end Loom
end Arc
end Arch

end Chambers.Ascend.Dune
