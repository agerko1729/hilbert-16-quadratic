import AscendDunePitchStart261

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

def bank (u:Flight p) (y:ℝ):=(u.path y).1
def rate (u:Flight p) (y:ℝ):=(p.field.eval (bank u y,y)).2
def rise (u:Flight p) (y:ℝ):=(p.field.eval (bank u y,y)).1/rate u y
def spread (u:Flight p) (z:Plane):=bank u z.2-z.1
def pressureC (u:Flight p) (z:Plane):=
  p.q*(bank u z.2+z.1)+z.2+(1-p.A)-rise u z.2*z.2
variable (u:Flight p)
theorem rate_eq (hy:0<y):rate u y=Flight.run p (u.tangent y) y:=by
  simp only [rate,bank,u.place hy,Params.field_eval,Flight.run,Bautin.Sky.rail,g]
  field_simp;ring
theorem rate_pos (hy:0<y):0<rate u y:=(rate_eq u hy).trans_gt (u.run_pos hy)
theorem bank_D (hy:0<y):HasDerivAt (bank u) (rise u y) y:=by
  have h₁:(vel (model p) (u.path y)).2=u.v (u.time y):=u.normal _
  have hx:HasDerivAt (fun r=>(u.path r).1)
    ((u.v (u.time y))⁻¹*(vel (model p) (u.path y)).1) y:=by
    rw [←evalu];exact (u.path_rate hy).fst
  apply hx.congr_deriv
  rw [←h₁,←evalu]
  simp only [rise,rate,bank,u.place hy]
  ring
theorem rate_cont (hy:0<y):ContinuousAt (rate u) y:=by
  have h:=(bank_D u hy).continuousAt
  unfold rate Field.eval Poly.eval;fun_prop
theorem pressure_cont (hy:0<z.2):ContinuousAt (pressureC u) z:=by
  have hb:ContinuousAt (fun z:Plane=>bank u z.2) z:=(bank_D u hy).continuousAt.comp (f:=Prod.snd) continuousAt_snd
  have hv:ContinuousAt (fun z:Plane=>rate u z.2) z:=(rate_cont u hy).comp (f:=Prod.snd) continuousAt_snd
  have hp:=rate_pos u hy
  unfold pressureC rise Field.eval Poly.eval
  fun_prop (disch:=positivity)
theorem split (z:Plane):rate u z.2-(p.field.eval z).2=z.2*spread u z:=by
  unfold rate spread
  rw [Params.field_eval,Params.field_eval];ring
theorem spread_D {g:ℝ→Plane} (hg:HasDerivAt g (p.field.eval (g t)) t) (hy:0<(g t).2):
    HasDerivAt (spread u ∘ g) (pressureC u (g t)*spread u (g t)) t:=by
  apply (((bank_D u hy).comp t hg.snd).fun_sub hg.fst).congr_deriv
  have he:rise u (g t).2*rate u (g t).2=(p.field.eval (bank u (g t).2,(g t).2)).1:=
    div_mul_cancel₀ _ (rate_pos u hy).ne'
  simp only [rate,Params.field_eval,pressureC,spread] at he ⊢
  linear_combination he
end Pitch
end Arc
end Arch

end Chambers.Ascend.Dune
