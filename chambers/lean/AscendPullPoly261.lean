import AscendFlatCubic261

/-! A differential comparison in the opposite graph. The
raw response is corrected by a rational shift of its slope.
The remaining first variation is a negative square. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Pull
open FourCycles (Params)
open FourCycles.Variation (lam b₀ κ)
open Ascend (Base LargerSide)
open Flight (run)
variable {p : Params}

def V (p : Params) : Base := (-p.direction.A,p.e*p.direction.A-p.A*p.direction.e+κ p*p.q^2,
  p.direction.j-b₀ p-2*p.j*p.direction.A/p.A)
def Rm (r : Params) (m y : ℝ) := (1-2*r.k*m)*y^2+(1-r.A+(2*r.q-1)*off r)*y-g r-2*r.q*dip r
def Ry (r : Params) (m y : ℝ) := 2*railA r m*y+railB r m
def Qy (r : Params) (m y : ℝ) := 2*m*y+off r
def RV (r : Params) (v : Base) (m y : ℝ) :=
  (v.2.1-v.1*m+((2*r.q-1)*m+1)*r.t*v.1)*y+
    v.2.2-v.1*off r+(1-r.A+2*r.q*off r-m)*r.t*v.1-(2*r.q*m+1)*r.t*v.1/(1+r.q)
def QV (r : Params) (v : Base) (y : ℝ) := r.t*v.1*(y+1-1/(1+r.q))
def factor (p : Params) := p.A/(1+p.A)+p.A*p.q
def G (p : Params) := p.A*(1-p.q*p.t)
def K (p : Params) (m y : ℝ) := (1+p.q)*p.t*m+lam p-G p*off p.flipped+
  (-G p*m-p.A*p.C)*y-κ p*y/(1+y)
def H (p : Params) (m y : ℝ) := factor p*res p.flipped m y + K p m y
def Hm (p : Params) (m y : ℝ) := factor p*Rm p.flipped m y+(1+p.q)*p.t-G p*y
def Hy (p : Params) (m y : ℝ) := factor p*Ry p.flipped m y-G p*m-p.A*p.C-κ p/(1+y)^2
def square (p : Params) (y : ℝ) := κ p*y*(p.q-1/(1+y))^2

theorem coef (h : LargerSide p) : κ p=lam p-p.C*p.A-p.e := by
  unfold κ
  rw [Ascend.height_eq h.hp]
  unfold Ascend.height Ascend.base Ascend.ceiling lam
  have := h.pos
  field_simp;ring

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem identity (h : LargerSide p) (m : ℝ) {y : ℝ} (hy : 0<y) :
    (RV p.flipped (V p) m y-y*Hy p m y-square p y)*Flight.run p.flipped m y +
    H p m y*(Rm p.flipped m y+y*Qy p.flipped m y) -
    res p.flipped m y*(QV p.flipped (V p) y+Hm p m y)=0 := by
  have ha := h.pos
  have hq := h.left
  unfold V RV QV square H Hm Hy K G factor Ry Rm Qy
  simp only [coef h,b₀,lam,Params.direction,Flight.run,res,railA,railB,off,dip,g,Params.t,Params.k,Params.flipped]
  field_simp
  ring

end Chambers.Bautin.Sky.Pull