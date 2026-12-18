import AscendPullPoly261
import AscendPullBound261

/-! The tangent correction and its logarithmic
ordinate derivative can both be written algebraically. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Pull
open FourCycles (Params)
open FourCycles.Variation (κ lam)
open Ascend (LargerSide)
variable {p : Params} (u : Flight p.flipped) {y : ℝ}

def shape (p : Params) (m y : ℝ) := H p m y / Flight.run p.flipped m y
def tilt (p : Params) (m n y : ℝ) :=
  (RV p.flipped (V p) m y-square p y+shape p m y*(Rm p.flipped m y-n*y^2)-n*QV p.flipped (V p) y)/
    Flight.run p.flipped m y

theorem R_D {f : ℝ → ℝ} {m' : ℝ} (hf : HasDerivAt f m' y) (r : Params) :
    HasDerivAt (fun y => res r (f y) y) (Rm r (f y) y*m'+Ry r (f y) y) y := by
  let t := hasDerivAt_id' y
  have ha := ((hf.const_add r.C).fun_sub ((hf.pow 2).const_mul r.k)).fun_mul (t.pow 2)
  have hb := (((hf.const_mul (1-r.A)).const_add r.e).fun_add
    (((hf.const_mul (2*r.q-1)).add_const 1).mul_const (off r))).fun_mul t
  have hc := (((ha.fun_add hb).add_const r.j).add_const ((1-r.A)*off r)).add_const (r.q*(off r)^2)
  have hd := (hc.fun_sub (hf.mul_const (g r))).fun_sub (((hf.const_mul (2*r.q)).add_const 1).mul_const (dip r))
  apply hd.congr_deriv
  simp only [Rm,Ry,railA,railB,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

theorem Q_D {f : ℝ → ℝ} {m' : ℝ} (hf : HasDerivAt f m' y) (r : Params) :
    HasDerivAt (fun y => Flight.run r (f y) y) (y^2*m'+Qy r (f y) y) y := by
  let t := hasDerivAt_id' y
  apply (((hf.fun_mul (t.pow 2)).fun_add (t.const_mul (off r))).add_const (g r-dip r)).congr_deriv
  simp only [Qy,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

theorem H_D {f : ℝ → ℝ} {m' : ℝ} (hf : HasDerivAt f m' y) (hy : 0<y) :
    HasDerivAt (fun y => H p (f y) y) (Hm p (f y) y*m'+Hy p (f y) y) y := by
  let t := hasDerivAt_id' y
  have hR := (R_D hf p.flipped).const_mul (factor p)
  have hA := (((hf.const_mul ((1+p.q)*p.t)).add_const (lam p)).sub_const (G p*off p.flipped))
  have hB := ((hf.const_mul (-G p)).sub_const (p.A*p.C)).fun_mul t
  have hC := (t.const_mul (κ p)).fun_div (t.const_add 1) (show 1+y≠0 by positivity)
  apply (hR.fun_add ((hA.fun_add hB).fun_sub hC)).congr_deriv
  unfold Hm Hy
  field_simp;ring

theorem move_D (hp : LargerSide p) (hy : 0<y) :
    HasDerivAt (fun y => shape p (u.tangent y) y)
      (tilt p (u.tangent y) (u.ratioTerm y) y / y) y := by
  have hf := u.tangent_rate hy
  have hh := (H_D (p:=p) hf hy).fun_div (Q_D hf p.flipped) (u.run_pos hy).ne'
  apply hh.congr_deriv
  let m := u.tangent y
  have he := identity hp m hy
  have hr := u.run_pos hy
  unfold tilt shape Flight.ratioTerm
  unfold m at he
  field_simp
  linear_combination -(Flight.run p.flipped (u.tangent y) y)*he

end Chambers.Bautin.Sky.Pull