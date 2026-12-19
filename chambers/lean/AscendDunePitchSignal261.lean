import AscendDunePitchCreate261
import AscendDunePitchLift261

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

namespace Pitch
open Dune.Course (integral)
variable {L R σ:ℝ} {V:ℝ→ℝ}

open Joint (Maps)
open FourCycles.Variation (restored dilated dilated_rate_general)
variable {J:Maps} {D:Point→ℝ} {β:Point} {U:ℝ→ℝ} {u:Flight p}

variable (u:Flight p) (c:Cord p (rate u) σ)

def horizontal (s:ℝ):Point:=shear - s • bias
def pushed (p:Params) (σ s t:ℝ):Point:=forceDir p σ + t • horizontal s
def lever (w:LargerSide p):Lift u where
  f y:=(Course.tail u w).f y+forceA u c y
  g y:=(Course.tail u w).g y+turnA u c y
  slope _ hy:=(((Course.tail u w).slope _ hy).fun_add (turnD u c w hy)).congr_deriv (by ring)
  bounded:=by
    obtain ⟨B,hB⟩:=(Course.tail u w).bounded
    obtain ⟨C,hC⟩:=bound u c
    refine ⟨B+C,fun y hy=>?_⟩
    simp only [mul_add]
    exact ⟨(abs_add_le _ _).trans (add_le_add (hB _ hy).1 (hC _ hy).1),
      (abs_add_le _ _).trans (add_le_add (hB _ hy).2 (hC _ hy).2)⟩
theorem action (w:LargerSide p) (hy:0<y):
    (lever u c w).act (pushed p σ s t).2 y= -κ p*c.rate y+t*(y-s):=by
  have he:=Course.tail_act u w hy
  have hv:=rate_pos u hy
  have hR:Course.rem u y*rate u y=κ p*(y*(1+y)/rate u y):=by
    unfold Course.rem
    rw [←rate_eq u hy];field_simp
  have hF:=div_mul_cancel₀ (forceA u c y*drag u y+κ p*(y*(1+y)/rate u y-σ+c.rate y)) hv.ne'
  change turnA u c y*rate u y=_ at hF
  simp only [Lift.act,Course.signal,Course.wind,Bautin.Sky.Press.V,RV,QV,←rate_eq u hy,hR] at he
  dsimp only [Lift.act,Course.signal,lever,pushed,horizontal,forceDir,Joint.pure,bias,shear,RV,QV]
  rw [←rate_eq u hy]
  unfold drag at hF
  dsimp
  linear_combination he - hF
theorem margin (h:Joint.Regular J p D β) (w:LargerSide p) (hb:β.2=base p)
    (hz:D β=0) (he:col D rad β=0) (hk:κ p<0) (hv:0<σ) (hs:col D (forceDir p σ) β=0) (s:ℝ):
    ∃l:Lift u,∀ᶠt in 𝓝[>] (0:ℝ),∀y,0<y→t*(1+y)≤l.act (pushed p σ s t).2 y:=by
  have hp:Port p (rate u) σ:=⟨w,fun _=>rate_cont u,fun _=>rate_pos u,hv⟩
  obtain ⟨L,R,hl,hu,hr,hh⟩:=estimate u h w hb hz he hk hv hs
  obtain ⟨c⟩:=hp.create hl hu hr hh
  obtain ⟨a,ha,hb⟩:=c.lower
  have hs:∀ᶠt in 𝓝 (0:ℝ),t*(1+s)< -κ p*a:=
    (continuousAt_id.mul continuousAt_const).eventually_mem (Iio_mem_nhds (by simpa using mul_pos (neg_pos.mpr hk) ha))
  refine ⟨lever u c w,?_⟩
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds] with t ht y hy
  rw [action u c w hy]
  linarith only [ht,mul_le_mul_of_nonneg_left (hb y hy) (neg_pos.mpr hk).le]
end Pitch
end Arc
end Arch

end Chambers.Ascend.Dune
