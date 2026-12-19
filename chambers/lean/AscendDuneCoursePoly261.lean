import AscendDuneChannelHitch261
import AscendPressBend261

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

def wind (p:Params):Ascend.Base:=((V p).1,(V p).2.1+κ p*p.k/p.A,(V p).2.2)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem forced (h:LargerSide p) (m y:ℝ) :
    (RV p (V p) m y-y*Hy p m y)*Flight.run p m y +
    H p m y*(Rm p m y+y*Qy p m y) -
    res p m y*(QV p (V p) y+Hm p m y)=κ p*y*(1+y):=by
  have ha := h.pos
  have hq := h.left
  unfold V RV QV H Hm Hy K G factor Ry Rm Qy
  simp only [Bautin.Sky.Pull.coef h,b₀,lam,Params.direction,Flight.run,res,railA,railB,off,Bautin.Sky.dip,g,Params.t,Params.k]
  field_simp
  ring
end Course
end Chambers.Ascend.Dune
