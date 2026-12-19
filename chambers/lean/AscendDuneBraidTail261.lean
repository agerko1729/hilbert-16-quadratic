import AscendDuneRillTight261
import AscendDunePitchEnd261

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
open FourCycles (Params)
open Arch.Arc.Loom
open Basin (Area)
variable {p:Params} {s t:ℝ} {v:Shelf.Site}

open Bautin.Sky (g off railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Course (rem rem_bound Lift wind signal)

theorem constantκ (h:Sun p) : κ p=lam p-p.C*p.A-p.e:=by
  unfold κ
  rw [Ascend.height_eq h.range]
  unfold Ascend.height Ascend.base Ascend.ceiling lam
  have := h.pos
  field_simp;ring
set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem forced (h:Sun p) (m y:ℝ) :
    (RV p (V p) m y-y*Hy p m y)*Bautin.Sky.Flight.run p m y +
    H p m y*(Rm p m y+y*Qy p m y) -
    res p m y*(QV p (V p) y+Hm p m y)=κ p*y*(1+y):=by
  have ha := h.pos
  have hq := h.left
  unfold V RV QV H Hm Hy K G factor Ry Rm Qy
  simp only [constantκ h,b₀,lam,Params.direction,Bautin.Sky.Flight.run,res,railA,railB,off,Bautin.Sky.dip,g,Params.t,Params.k]
  field_simp
  ring

variable (u:Bautin.Sky.Flight p)
theorem moveD (hp:Sun p) (hy:0<y):
    HasDerivAt (fun y=>shape p (u.tangent y) y)
      ((tilt p (u.tangent y) (u.ratioTerm y) y-rem u y)/y) y:=by
  have hf:=u.tangent_rate hy
  have hh:=(Bautin.Sky.Press.H_D (p:=p) hf hy).fun_div (Q_D hf p) (u.run_pos hy).ne'
  apply hh.congr_deriv
  have he:=forced hp (u.tangent y) y
  have hr:=u.run_pos hy
  unfold tilt shape rem Bautin.Sky.Flight.ratioTerm
  field_simp
  linear_combination -(Bautin.Sky.Flight.run p (u.tangent y) y)*he
def tail (hp:Sun p) : Lift u where
  f y:=shape p (u.tangent y) y
  g y:=tilt p (u.tangent y) (u.ratioTerm y) y-rem u y
  slope _:=moveD u hp
  bounded:=by
    obtain ⟨B,_,hB⟩:=Bautin.Sky.Press.bound u
    obtain ⟨C,hC⟩:=rem_bound u
    have ha:0≤C:=(abs_nonneg _).trans (hC _ zero_lt_one)
    refine ⟨B+C,fun y hy=>⟨((hB y hy).1.trans (le_add_of_nonneg_right ha)),?_⟩⟩
    rw [mul_sub];exact (abs_sub _ _).trans (add_le_add (hB y hy).2 (hC _ hy))
theorem tail_act (hp:Sun p) (hy:0<y):
    (tail u hp).act (wind p) y=κ p*p.k/p.A*y+rem u y*Bautin.Sky.Flight.run p (u.tangent y) y:=by
  have he:tilt p (u.tangent y) (u.ratioTerm y) y * Bautin.Sky.Flight.run p (u.tangent y) y=
      RV p (V p) (u.tangent y) y+shape p (u.tangent y) y*(Rm p (u.tangent y) y-u.ratioTerm y*y^2)
        -u.ratioTerm y*QV p (V p) y :=
    div_mul_cancel₀ _ (u.run_pos hy).ne'
  simp only [Lift.act,tail,signal,sub_mul,he,RV,QV,wind];ring

end Braid
end Chambers.Ascend.Dune
