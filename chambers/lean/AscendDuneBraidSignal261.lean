import AscendDuneBraidLift261
import AscendDuneBraidCharge261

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
namespace Braid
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
open FourCycles Confinement Restoration One.Stable
open Load (Thread)
open Arch.Arc
open Motion (col Q)
open Joint (loc)
open Dune.Course (integral)
variable {L R:ℝ} {σ:Plane} {V:ℝ→ℝ}

open Joint (Maps)
open FourCycles.Variation (restored dilated dilated_rate_general)
variable {J:Maps} {D:Point→ℝ} {β:Point} {U:ℝ→ℝ} {u:Flight p}

variable (u:Flight p) (c:Cord p (Pitch.rate u) σ)

def horizontal (s:ℝ):Point:=shear - s • bias
def pushed (p:Params) (σ:Plane) (s t:ℝ):Point:=forceDir p σ + t • horizontal s
def lever (w:Sun p):Lift u where
  f y:=(tail u w).f y+forceA u c y
  g y:=(tail u w).g y+turnA u c y
  slope _ hy:=(((tail u w).slope _ hy).fun_add (turnD u c w hy)).congr_deriv (by ring)
  bounded:=by
    obtain ⟨B,hB⟩:=(tail u w).bounded
    obtain ⟨C,hC⟩:=bound u c
    refine ⟨B+C,fun y hy=>?_⟩
    simp only [mul_add]
    exact ⟨(abs_add_le _ _).trans (add_le_add (hB _ hy).1 (hC _ hy).1),
      (abs_add_le _ _).trans (add_le_add (hB _ hy).2 (hC _ hy).2)⟩
theorem action (w:Sun p) (hy:0<y):
    (lever u c w).act (pushed p σ s t).2 y= -κ p*c.rate y+t*(y-s):=by
  have he:=tail_act u w hy
  have hv:=Pitch.rate_pos u hy
  have hR:Course.rem u y*Pitch.rate u y=κ p*(y*(1+y)/Pitch.rate u y):=by
    unfold Course.rem
    rw [←Pitch.rate_eq u hy];field_simp
  have hF:=div_mul_cancel₀ (forceA u c y*drag u y+κ p*(y*(1+y)/Pitch.rate u y-(σ.1+σ.2*y)+c.rate y)) hv.ne'
  change turnA u c y*Pitch.rate u y=_ at hF
  simp only [Lift.act,Course.signal,Course.wind,Bautin.Sky.Press.V,RV,QV,←Pitch.rate_eq u hy,hR] at he
  dsimp only [Lift.act,Course.signal,lever,pushed,horizontal,forceDir,Joint.pure,bias,shear,RV,QV]
  rw [←Pitch.rate_eq u hy]
  unfold drag at hF
  dsimp
  linear_combination he - hF

theorem strong (h:Joint.Regular J p D β) (w:Sun p) (hb:β.2=base p)
    (hz:D β=0) (he:col D rad β=0) (hk:0<κ p) (hw:p.q<1/2)
    (hv:0<σ.1) (h₁:0≤σ.2) (hs:col D (forceDir p σ) β=0):
    ∃l:Lift u,∃r>0,∀y,0<y→l.act (forceDir p σ).2 y≤ -r*(1+y):=by
  have hp:Port p (Pitch.rate u) σ:=⟨w,hw,fun _=>Pitch.rate_cont u,fun _=>Pitch.rate_pos u,hv,h₁⟩
  obtain ⟨L,R,hl,hu,hr,hh⟩:=estimate u h w hb hz he hk hw hv h₁ hs
  obtain ⟨c⟩:=hp.create hl hu hr hh
  obtain ⟨a,ha,hb⟩:=c.lower
  obtain ⟨b,r,hr,hT⟩:=Bautin.Sky.Press.allowance u (mul_pos hk ha)
  refine ⟨(lever u c w).edit (-b),r,hr,fun y hy=>?_⟩
  rw [Lift.adjust _ _ hy]
  have hh:=action u c w hy (s:=0) (t:=0)
  simp only [pushed,zero_smul,add_zero,zero_mul] at hh
  rw [hh]
  have hK:=mul_le_mul_of_nonneg_right (hT _ (u.sheet_mem hy)) (add_pos zero_lt_one hy).le
  rw [show (u.sheet y).1=y/(1+y) from rfl] at hK
  field_simp at hK
  linarith only [hK,mul_le_mul_of_nonneg_left (hb y hy) hk.le]

end Braid
end Chambers.Ascend.Dune
