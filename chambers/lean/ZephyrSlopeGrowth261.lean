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

variable (u:Flight p)
def poly (y:ℝ):=P p (Pitch.bank u y) y
def low (p:Params) (m:ℝ):= -p.k*(off p)^2+p.k*Bautin.Sky.dip p*m-Bautin.Sky.dip p+v₁ p*off p+w₁ p-res p m 0
def high (p:Params) (m:ℝ):= -2*p.k*off p*m+off p+v₁ p*m+z₁ p-railB p m
theorem scale (w:Sun p) (hy:0<y):poly u y/y=res p (u.tangent y) y + high p (u.tangent y)*y+low p (u.tangent y):=by
  have hw:=w.left
  have he:d₁ p=(v₁ p-p.k*off p)*Bautin.Sky.dip p:=by
    unfold d₁ v₁ off Bautin.Sky.dip Params.t;field_simp;ring
  unfold poly P Pitch.bank
  rw [u.place hy,he]
  simp only [Bautin.Sky.rail,low,high,u₁,res,railB]
  field_simp;ring
theorem size (w:Sun p):∃K,∀y,0<y→|poly u y/(y*(1+y))|≤K:=by
  obtain ⟨B,hB⟩:=u.res_growth
  let f:=fun z:Base=> |high p z.2.1*z.1+low p z.2.1*(1-z.1)|
  have he:Continuous f:=by unfold f high low railB res;fun_prop
  obtain ⟨C,hC⟩:=(u.swept_compact.image he).bddAbove
  refine ⟨B+C,fun y hy=>?_⟩
  have hv:poly u y/(y*(1+y))=res p (u.tangent y) y/(1+y)+
      (high p (u.sheet y).2.1*(u.sheet y).1+low p (u.sheet y).2.1*(1-(u.sheet y).1)):=by
    rw [←div_div,scale u w hy]
    simp only [Flight.sheet,Flight.wing]
    field_simp;ring
  rw [hv]
  exact (abs_add_le ..).trans (add_le_add (hB _ hy) (hC (mem_image_of_mem f (u.sheet_mem hy))))
theorem polyD (hp:Sun p) (hy:0<y):
    HasDerivAt (poly u) (B p (Pitch.rate u) y*poly u y+LP p (Pitch.bank u y) y/Pitch.rate u y) y:=by
  apply (dpoly (p:=p) (Pitch.bank_D u hy) (hasDerivAt_id' y)).congr_deriv
  have hv:=Pitch.rate_pos u hy
  have he:=Load.trace_split (z:=(Pitch.bank u y,y)) hp hy
  unfold B poly Pitch.rise LP
  rw [he]
  unfold Pitch.rate at hv ⊢
  field_simp;ring
end Zephyr.Slope
end Chambers.Ascend.Dune
