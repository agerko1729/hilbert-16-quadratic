import AscendPullSlope261

/-! Tangent correction of a northern saddle graph
on the zero trace sheet. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Press
open FourCycles (Params)
open FourCycles.Variation (lam b₀)
open Ascend (Base LargerSide)
open Pull (Rm Ry RV QV Qy)
variable {p : Params}

def V (p : Params) : Base := (p.direction.A,p.direction.e,p.direction.j-b₀ p)
def factor (p : Params) := 1/(1+p.A)
def G (p : Params) := 1-p.q*p.t
def K (p : Params) (m y : ℝ) := (1+p.q)*p.t*m+lam p+G p*off p+
  (G p*m+p.C)*y
def H (p : Params) (m y : ℝ) := factor p*res p m y + K p m y
def Hm (p : Params) (m y : ℝ) := factor p*Rm p m y+(1+p.q)*p.t+G p*y
def Hy (p : Params) (m y : ℝ) := factor p*Ry p m y+G p*m+p.C


set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem identity (h : LargerSide p) (ht : p.R p.A=0) (m : ℝ) {y : ℝ} (_hy : 0<y) :
    (RV p (V p) m y-y*Hy p m y)*Flight.run p m y +
    H p m y*(Rm p m y+y*Qy p m y) -
    res p m y*(QV p (V p) y+Hm p m y)=0 := by
  have ha := h.pos
  have hq := h.left
  unfold V RV QV H Hm Hy K G factor Ry Rm Qy
  have hj : p.j=Ascend.ceiling p p.A p.e := sub_eq_zero.mp ((Ascend.height_eq h.hp).symm.trans ht)
  simp only [b₀,lam,Params.direction,Flight.run,res,railA,railB,off,dip,g,Params.t,Params.k,hj,Ascend.ceiling,Params.t]
  field_simp
  ring

end Chambers.Bautin.Sky.Press