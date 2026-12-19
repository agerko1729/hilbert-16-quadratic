import AscendDuneCourseBack261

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
namespace Course
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open FourCycles (Poly Field)
def bpoly (p:Params):Poly:=⟨0,p.A,p.A*p.C,-p.q*p.t,-lam p,(1+p.q)*p.t^2/p.A⟩
def correction (p:Params) (z:Plane):=
  (bpoly p).eval z+κ p*(z.2^2/(1+z.2))-
    Bautin.Sky.Pull.factor p*FourCycles.wedge (p.flipped.field.eval z) z
set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem vector_eq (h:LargerSide p) {z:Plane} (hy:0<z.2):
    (bpoly p).dx z*(p.flipped.field.eval z).1+(bpoly p).dy z*(p.flipped.field.eval z).2+
      κ p*((2*z.2+z.2^2)/(1+z.2)^2)*(p.flipped.field.eval z).2-
      Bautin.Sky.Pull.factor p*FourCycles.wedge (p.flipped.field.eval z)
        (p.flipped.field.eval z-FourCycles.Retention.jac p.flipped.field z z) =
    p.flipped.field.trace z*((bpoly p).eval z+κ p*(z.2^2/(1+z.2)))+
     FourCycles.wedge (p.flipped.field.eval z) (Joint.Regular.vector p.flipped (0,turned p (wind p)) z)+
      response p z.2*(p.flipped.field.eval z).2:=by
  have ha:=h.pos
  have hq:=h.left
  simp only [response,Bautin.Sky.Pull.square,Bautin.Sky.Pull.factor,Joint.Regular.vector,wind,V,
    turned,FourCycles.wedge,bpoly,Bautin.Sky.Pull.coef h,b₀,lam,FourCycles.Retention.jac,Params.direction,
    Params.field,Params.flipped,Field.eval,Field.trace,Poly.dx,Poly.dy,Poly.eval,Params.k,Params.t]
  dsimp;field_simp;ring
end Course
end Chambers.Ascend.Dune
