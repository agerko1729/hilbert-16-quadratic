import SctJetWide261

/-! A cubic polynomial representative of the
    angular/affine collision variation in the
    coordinates of the double finite zero. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Bend
open Chambers.Affine
structure Data where
  A : ℝ
  D : ℝ
  V : ℝ
  η : ℝ

namespace Data
variable (m : Data)
def M := 1+m.V
def amp := (2*m.V-1)*m.A-m.M*m.D
def τ := (1-m.V)*m.D+(1-2*m.V)*m.A
def da := -m.A*(3*m.A^2+2*m.A*m.D+m.M)
def dd := -m.D*(m.M+m.A^2)
def dv := m.η*m.D*m.amp+m.A*m.τ

def L (p : Plane) := 1-p.1
def pole (p : Plane) := L p+m.D*p.2
def chord (p : Plane) := L p-m.A*p.2
def Q (p : Plane) := p.1*m.pole p-m.V*p.2^2
def W (p : Plane) : Plane := (-p.2*m.chord p,m.Q p)
def DQ (p v : Plane) := v.1*m.pole p+p.1*(-v.1+m.D*v.2)-2*m.V*p.2*v.2
def DW (p v : Plane) : Plane := (-v.2*m.chord p+p.2*(v.1+m.A*v.2),m.DQ p v)
def rate (p : Plane) : Plane := (m.da*p.2^2,m.dd*p.1*p.2-m.dv*p.2^2)
def T (p : Plane) := m.D*p.1+(1-2*m.V)*p.2
def coeff := 3*m.A^2+2*m.A*m.D-m.M
def tail (p : Plane) := L p+(m.D+2*m.A)*p.2
def S (p : Plane) := m.coeff*p.2^2+m.chord p*m.tail p
def DS (p v : Plane) := 2*m.coeff*p.2*v.2-(v.1+m.A*v.2)*m.tail p+
    m.chord p*(-v.1+(m.D+2*m.A)*v.2)
def J (e : ℝ) (p : Plane) := (2*m.M*L p+e*p.2)*m.Q p + m.chord p*m.S p
def DJ (e : ℝ) (p v : Plane) :=
    (e*v.2-2*m.M*v.1)*m.Q p+(2*m.M*L p+e*p.2)*m.DQ p v-
      (v.1+m.A*v.2)*m.S p + m.chord p*m.DS p v
def main (p : Plane) := m.amp*p.2^2*m.chord p*(L p+m.η*m.D*p.2)
def extra (p : Plane) := (m.Q p)^2+p.2*m.DQ p (m.W p)-m.T p*p.2*m.Q p

set_option maxHeartbeats 2000000 in
theorem calculate (e : ℝ) (p : Plane) :
    m.DJ e p (m.W p)-m.T p*m.J e p-wedge (m.rate p) (m.W p)=m.main p+e*m.extra p := by
  unfold DJ J extra main wedge W rate S DS coeff tail da dd dv amp τ T DQ Q chord pole L M
  ring

theorem trace (p a b : Plane) : wedge (m.DW p a) b+wedge a (m.DW p b)=m.T p*wedge a b := by
  unfold DW DQ T chord pole L wedge;ring

def denom (p : Plane) := (m.Q p)^2+p.2^2
def jet (e : ℝ) (p : Plane) : Plane :=
  (2*m.M*L p+e*p.2+m.chord p*m.Q p*m.S p/m.denom p,p.2*m.S p/m.denom p)

theorem smooth {e : ℝ} {p : Plane} (h : m.denom p≠0) : ContDiffAt ℝ 1 (m.jet e) p := by
  unfold jet denom S chord tail Q pole L at *;fun_prop (disch:=assumption)
theorem jet_id {p : Plane} (e : ℝ) (h : m.denom p≠0) :
    wedge (m.jet e p) (m.W p)=m.J e p := by
  unfold jet W J wedge;dsimp only;field_simp;unfold denom;ring

variable {x : ℝ→Plane} {t : ℝ} {u : Plane}
theorem Q_diff (h : HasDerivAt x u t) : HasDerivAt (m.Q ∘ x) (m.DQ (x t) u) t := by
  have hx : HasDerivAt (fun r=>(x r).1) u.1 t:=h.fst
  have hy : HasDerivAt (fun r=>(x r).2) u.2 t:=h.snd
  apply ((hx.mul ((hx.const_sub 1).add (hy.const_mul m.D))).sub
    ((hy.pow 2).const_mul m.V)).congr_deriv
  simp [DQ,pole,L];ring

theorem W_diff (h : HasDerivAt x u t) : HasDerivAt (m.W ∘ x) (m.DW (x t) u) t := by
  have hx : HasDerivAt (fun r=>(x r).1) u.1 t:=h.fst
  have hy : HasDerivAt (fun r=>(x r).2) u.2 t:=h.snd
  have hp := (hy.neg.mul ((hx.const_sub 1).sub (hy.const_mul m.A))).prodMk (m.Q_diff h)
  apply hp.congr_deriv
  simp [DW,chord,L];ring

theorem J_diff (e : ℝ) (h : HasDerivAt x u t) : HasDerivAt (m.J e ∘ x) (m.DJ e (x t) u) t := by
  have hx : HasDerivAt (fun r=>(x r).1) u.1 t:=h.fst
  have hy : HasDerivAt (fun r=>(x r).2) u.2 t:=h.snd
  have hl:=hx.const_sub 1
  have hc:=hl.sub (hy.const_mul m.A)
  have ht:=hl.add (hy.const_mul (m.D+2*m.A))
  have hs:=((hy.pow 2).const_mul m.coeff).add (hc.mul ht)
  have hp:=((((hl.const_mul (2*m.M)).add (hy.const_mul e)).mul (m.Q_diff h)).add (hc.mul hs))
  apply hp.congr_deriv
  simp [DJ,DS,S,chord,tail,L];ring

end Data
end Chambers.Sct.Bend