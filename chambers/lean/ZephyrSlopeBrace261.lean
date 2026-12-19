import ZephyrSlopeCancel261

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

namespace Brace
structure Cord (p:Params) (V:ℝ→ℝ) (σ:Plane) where
  U:ℝ→ℝ
  rate:ℝ→ℝ
  derivative:∀y,0<y→HasDerivAt U (B p V y*U y+y*(1+y)/V y-(σ.1+σ.2*y)+rate y) y
  lower:∃a>0,∀y,0<y→a≤rate y
  upper:∃b,∀y,0<y→|U y/(y*(1+y))|+|rate y|≤b


variable (u:Flight p) (c:Cord p (Pitch.rate u) σ)

def drag (y:ℝ):=Rm p (u.tangent y) y-u.ratioTerm y*y^2
def forceA (y:ℝ):=κ p*c.U y/(y*Pitch.rate u y)
def turnA (y:ℝ):=
  (forceA u c y*drag u y+κ p*(y*(1+y)/Pitch.rate u y-(σ.1+σ.2*y)+c.rate y))/Pitch.rate u y
theorem drift (w:Sun p) (hy:0<y):
    HasDerivAt (Pitch.rate u) ((B p (Pitch.rate u) y*y*Pitch.rate u y-drag u y-Pitch.rate u y)/y) y:=by
  have he:Pitch.rate u=ᶠ[𝓝 y] (fun y=>Flight.run p (u.tangent y) y):=
    (eventually_gt_nhds hy).mono (fun _ h=>Pitch.rate_eq u h)
  apply ((Q_D (u.tangent_rate hy) p).congr_of_eventuallyEq he).congr_deriv
  have hV:=Pitch.rate_pos u hy
  have hq:=w.left
  unfold B drag
  field_simp
  rw [Pitch.rate_eq u hy]
  simp only [Params.k,Params.h,Rm,Qy,Flight.run,g]
  field_simp;ring
theorem turnD (w:Sun p) (hy:0<y):HasDerivAt (forceA u c) (turnA u c y/y) y:=by
  have hv:=Pitch.rate_pos u hy
  apply (((c.derivative y hy).const_mul (κ p)).fun_div ((hasDerivAt_id' y).fun_mul (drift u w hy))
    (mul_pos hy hv).ne').congr_deriv
  unfold turnA forceA;field_simp;ring

def normDrag (p:Params) (v:Base):=
  (1-2*p.k*v.2.1-v.2.2)*v.1^2+(1-p.A+(2*p.q-1)*off p)*v.1*(1-v.1)-(Bautin.Sky.g p+2*p.q*Bautin.Sky.dip p)*(1-v.1)^2
theorem norm_eq (hy:0<y):normDrag p (u.sheet y)=drag u y/(1+y)^2:=by
  simp only [normDrag,Flight.sheet,Flight.wing,drag,Rm]
  field_simp;ring
def boundF (p:Params) (v:Base) (w:Plane):=κ p*w.1/Flight.rateQ p v
def boundG (p:Params) (σ:Plane) (v:Base) (w:Plane):=
  (boundF p v w*normDrag p v+κ p*((1-v.1)*(v.1/Flight.rateQ p v-σ.1+w.2)-σ.2*v.1))/Flight.rateQ p v
theorem scaled (hy:0<y):
    (1+y)*forceA u c y=boundF p (u.sheet y) (c.U y/(y*(1+y)),c.rate y) ∧
    (1+y)*turnA u c y=boundG p σ (u.sheet y) (c.U y/(y*(1+y)),c.rate y):=by
  have hv:=Pitch.rate_pos u hy
  simp only [boundG,boundF,turnA,forceA,norm_eq u hy,u.rate_eq hy,←Pitch.rate_eq u hy,
    show (u.sheet y).1=y/(1+y) from rfl]
  constructor <;> field_simp <;> ring
theorem bound :∃K,∀y,0<y→|(1+y)*forceA u c y|≤K ∧ |(1+y)*turnA u c y|≤K:=by
  obtain ⟨L,hL⟩:=c.upper
  let C:=u.swept ×ˢ (Icc (-L) L ×ˢ Icc (-L) L)
  let f:=fun v:Base×Plane=>|boundF p v.1 v.2|+|boundG p σ v.1 v.2|
  have hC:IsCompact C:=u.swept_compact.prod (isCompact_Icc.prod isCompact_Icc)
  have hf:ContinuousOn f C:=by
    intro v hv
    have he:=u.rate_pos hv.1
    have hh:ContinuousAt (fun v:Base×Plane=>Flight.rateQ p v.1) v:=by unfold Flight.rateQ;fun_prop
    apply ContinuousAt.continuousWithinAt
    unfold f boundG boundF normDrag;fun_prop (disch:=positivity)
  obtain ⟨K,hK⟩:=(hC.image_of_continuousOn hf).bddAbove
  refine ⟨K,fun y hy=>?_⟩
  obtain ⟨h₁,h₂⟩:=scaled u c hy
  have hV:(u.sheet y,c.U y/(y*(1+y)),c.rate y)∈C:=⟨u.sheet_mem hy,
    abs_le.mp ((le_add_of_nonneg_right (abs_nonneg _)).trans (hL _ hy)),
    abs_le.mp ((le_add_of_nonneg_left (abs_nonneg _)).trans (hL _ hy))⟩
  have hP:=hK (mem_image_of_mem f hV)
  rw [h₁,h₂]
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans hP,(le_add_of_nonneg_left (abs_nonneg _)).trans hP⟩

end Brace
end Zephyr.Slope
end Chambers.Ascend.Dune
