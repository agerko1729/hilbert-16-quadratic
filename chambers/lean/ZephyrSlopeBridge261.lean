import ZephyrSlopeGrowth261
import ZephyrSlopeBrace261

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

variable (u:Flight p) (c:Cord p (Pitch.rate u) σ)
def play (y:ℝ):=touch p c.U y-poly u y/d₂ p
def light (y:ℝ):=n₁ p/d₂ p*c.rate y
theorem playD (w:Peak p) (hy:0<y):
    HasDerivAt (play u c)
      (B p (Pitch.rate u) y*play u c y+y*(1+y)/Pitch.rate u y-((tune p σ).1+(tune p σ).2*y)+light u c y) y:=by
  have h:=c.derivative y hy
  apply ((touchD (p:=p) hy h.differentiableAt).fun_sub ((polyD u w.toSun hy).div_const _)).congr_deriv
  have he:=cancel (σ:=σ) (z:=(Pitch.bank u y,y)) w hy h.differentiableAt
  rw [Braid.cost,cost,(touchD hy h.differentiableAt).deriv,h.deriv] at he
  rw [h.deriv]
  simp only [force,Braid.force,show (p.field.eval (Pitch.bank u y,y)).2=Pitch.rate u y from rfl] at he
  have hh:=w.charge_pos
  have ht:=Pitch.rate_pos u hy
  unfold play light B
  unfold B at he
  field_simp at he ⊢
  linear_combination he
theorem play_bound (w:Peak p) (h₁:σ.2=0):∃K,∀y,0<y→|play u c y/(y*(1+y))|+|light u c y|≤K:=by
  obtain ⟨F,hF⟩:=size u w.toSun
  obtain ⟨N,hN⟩:=c.upper
  simp only [h₁,zero_mul,sub_zero] at hN
  let f:=fun z:ℝ×Plane×ℝ=> |n₁ p/d₂ p*(z.1+z.2.1.1)*(1-z.1)-z.2.2/d₂ p|+|n₁ p/d₂ p*z.2.1.2|
  let S:=Icc (0:ℝ) 1 ×ˢ (Icc (-N) N ×ˢ Icc (-N) N) ×ˢ Icc (-F) F
  have hf:Continuous f:=by unfold f;fun_prop
  have hC:IsCompact S:=isCompact_Icc.prod ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)
  obtain ⟨K,hK⟩:=(hC.image hf).bddAbove
  refine ⟨K,fun y hy=>?_⟩
  let z:ℝ×Plane×ℝ:=(y/(1+y),(c.U y/y,c.rate y),poly u y/(y*(1+y)))
  have he:z∈S:=⟨⟨(by change 0≤y/(1+y);positivity), (div_le_one (by positivity)).mpr (by linarith)⟩,
    ⟨abs_le.mp ((le_add_of_nonneg_right (abs_nonneg _)).trans (hN y hy)),abs_le.mp ((le_add_of_nonneg_left (abs_nonneg _)).trans (hN y hy))⟩,abs_le.mp (hF y hy)⟩
  have hu:play u c y/(y*(1+y))=n₁ p/d₂ p*(z.1+z.2.1.1)*(1-z.1)-z.2.2/d₂ p:=by
    have :=w.charge_pos
    simp only [z,play,touch,pad]
    field_simp;ring
  rw [hu]
  exact hK (mem_image_of_mem f he)
def convertCord (w:Peak p) (h₁:σ.2=0):Brace.Cord p (Pitch.rate u) (tune p σ) where
  U:=play u c
  rate:=light u c
  derivative _:=playD u c w
  upper:=play_bound u c w h₁
  lower:=by
    obtain ⟨a,ha,h⟩:=c.lower
    have hk:=div_pos w.gain_pos w.charge_pos
    exact ⟨_,mul_pos hk ha,fun y hy=>mul_le_mul_of_nonneg_left (h y hy) hk.le⟩
end Zephyr.Slope
end Chambers.Ascend.Dune
