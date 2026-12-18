import AscendPressPoly261
import AscendPullBound261

/-! The tangent correction and its logarithmic
ordinate derivative can both be written algebraically. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Press
open FourCycles (Params)
open FourCycles.Variation (κ lam)
open Ascend (LargerSide)
open Pull (Rm Ry RV QV Qy Q_D R_D)
variable {p : Params} (u : Flight p) {y : ℝ}

def shape (p : Params) (m y : ℝ) := H p m y / Flight.run p m y
def tilt (p : Params) (m n y : ℝ) :=
  (RV p (V p) m y+shape p m y*(Rm p m y-n*y^2)-n*QV p (V p) y)/
    Flight.run p m y

theorem H_D {f : ℝ → ℝ} {m' : ℝ} (hf : HasDerivAt f m' y) (_hy : 0<y) :
    HasDerivAt (fun y => H p (f y) y) (Hm p (f y) y*m'+Hy p (f y) y) y := by
  let t := hasDerivAt_id' y
  have hR := (R_D hf p).const_mul (factor p)
  have hA := (((hf.const_mul ((1+p.q)*p.t)).add_const (lam p)).add_const (G p*off p))
  have hB := ((hf.const_mul (G p)).add_const p.C).fun_mul t
  apply (hR.fun_add (hA.fun_add hB)).congr_deriv
  unfold Hm Hy
  ring

theorem move_D (hp : LargerSide p) (ht : p.R p.A=0) (hy : 0<y) :
    HasDerivAt (fun y => shape p (u.tangent y) y)
      (tilt p (u.tangent y) (u.ratioTerm y) y / y) y := by
  have hf := u.tangent_rate hy
  have hh := (H_D (p:=p) hf hy).fun_div (Q_D hf p) (u.run_pos hy).ne'
  apply hh.congr_deriv
  let m := u.tangent y
  have he := identity hp ht m hy
  have hr := u.run_pos hy
  unfold tilt shape Flight.ratioTerm
  unfold m at he
  field_simp
  linear_combination -(Flight.run p (u.tangent y) y)*he

end Chambers.Bautin.Sky.Press