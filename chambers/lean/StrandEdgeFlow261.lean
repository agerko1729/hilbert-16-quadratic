import StrandStock261

/-! A graph barrier for the ascending branch
    from the upper return section down to a
    height Y tending to zero. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Fade
open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
open ChamberWeakWall (Wall)
variable {p:Params} {z:Space}
namespace Edge
variable {d u r l N B T Y q C A:ℝ}
def fence (p:Params) (B r T y:ℝ):=B*K r T y-B*y-D p/y
def border (p:Params) (B r T:ℝ) (w:Plane):=w.1-fence p B r T w.2
def flow (p:Params) (B r T:ℝ) (w:Plane):=
  (p.field.eval w).1-(r*B*K r T w.2-B*w.2+D p/w.2)/w.2*(p.field.eval w).2
def speed (p:Params) (w:Plane):=w.1+2*D p/w.2
theorem vertical {w:Plane} (hy:w.2≠0):(p.field.eval w).2=w.2*speed p w:=by
  rw [Params.field_eval];unfold speed D Params.t
  dsimp only;field_simp
theorem slope {y:ℝ} (hy:0<y):HasDerivAt (fence p B r T)
    ((r*B*K r T y-B*y+D p/y)/y) y:=by
  have he:=(Real.hasDerivAt_rpow_const (p:=r) (.inl hy.ne')).const_mul (T^(1-r))
  refine ((((he.div_const 2).const_mul B).fun_sub ((hasDerivAt_id' y).const_mul B)).fun_sub
    ((hasDerivAt_const y (D p)).fun_div (hasDerivAt_id' y) hy.ne')).congr_deriv ?_
  rw [K,Real.rpow_sub hy,Real.rpow_one]
  field_simp;ring

namespace Stock
variable (h:Stock p B d u r N T Y) {y:ℝ}
include h
theorem pressure {X Z E:ℝ} (hy:0<y) (hh:y≤T) (he:0<E) (hez:Z*E≤B*N)
    (hZ:Z=B*y) (hx:B*K r T Y≤X) (hX:X≤B*T/2):
    p.q*(X-Z-E)^2+(1-p.A+y)*(X-Z-E)+p.C*y^2+p.e*y+p.j-(r*X-Z+E)*(X-Z+E)<0:=by
  have hp:=h.qp
  have hu:=h.qu
  have hr:=h.rules.index
  have hs:=h.rules.short
  have hb:=h.factor
  have hn:=h.np
  have hT:=h.Tp
  have hK:=Kpos (r:=r) hT h.rules.low
  have hv:0<X:=(mul_pos hb hK).trans_le hx
  have hw:y≤Z:=hZ.symm ▸ le_mul_of_one_le_left hy.le h.Bbig.le
  have hz:=hy.trans_le hw
  let J:=B^2*N*T
  let U:=B^2*T*y
  have ht:0<U:=by unfold U;positivity
  have hi:0<J:=by unfold J;positivity
  have hi₁:20*J<(r-p.q)*X^2:=by
    have ha:=mul_lt_mul_of_pos_left h.rules.square (sq_pos_of_pos hb)
    have hd:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos hb hK).le hx 2) (sub_nonneg.mpr h.rules.above.le)
    have hu:=mul_le_mul_of_nonneg_right (sub_le_sub_left h.index.2 r) (sq_nonneg X)
    unfold J;linarith only [ha,hd,hu]
  have hi₂:(1+r+2*p.q)*E*X≥0:=by positivity
  have hi₃:(1+r-2*p.q)*Z*X≤2*Z*X:=by
    gcongr;linarith only [hp,hs]
  have hi₄:p.C*y^2≤Z^2:=by rw [hZ,mul_pow,h.equal];linarith only [sq_nonneg y]
  have hi₅:p.q*Z^2≤U:=by
    apply (mul_le_of_le_one_left (sq_nonneg _) (by linarith only [hu])).trans
    rw [hZ];unfold U
    linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg (sq_nonneg B) hy.le)]
  have hi₆:2*Z*X≤U:=by
    have ha:=mul_le_mul_of_nonneg_left hX hz.le
    rw [hZ] at ha ⊢;unfold U;linarith only [ha]
  have hi₇:(1-p.A+y)*X≤Z*X:=mul_le_mul_of_nonneg_right (by linarith only [hw,h.big]) hv.le
  have hi₈:-(1-p.A+y)*(Z+E)≤N*(Z+E):=mul_le_mul_of_nonneg_right (by linarith only [hy,h.top]) (add_pos hz he).le
  have hi₉:N*Z≤U:=by
    rw [hZ];unfold U
    have ht:N≤B*T:=le_trans (by linarith only [hn,h.rules.high]) (le_mul_of_one_le_left hT.le h.Bbig.le)
    linarith only [mul_le_mul_of_nonneg_right ht (mul_pos hb hy).le]
  have he₁:(2+2*p.q)*Z*E≤3*J:=by
    have hc:2+2*p.q≤3:=by linarith only [hu]
    have hh:B*N≤J:=by
      have hp:1≤B*T:=one_le_mul_of_one_le_of_one_le h.Bbig.le h.rules.long.le
      unfold J;linarith only [mul_le_mul_of_nonneg_right hp (mul_pos hb hn).le]
    linarith only [mul_le_mul_of_nonneg_right hc (mul_pos hz he).le,hez,hh]
  have he₂:(p.q-1)*E^2+N*E≤J:=by
    have ht:N≤B^2*T:=le_trans (by linarith only [hn,h.rules.high]) (le_mul_of_one_le_left hT.le h.Bh.le)
    have hd:0≤(1/2-p.q)*E^2:=mul_nonneg (by linarith only [hu]) (sq_nonneg E)
    unfold J;linarith only [hd,sq_nonneg (N-E),mul_le_mul_of_nonneg_right ht hn.le,sq_nonneg N]
  have he₃:p.e*y= -8*U:=by rw [h.size];unfold U;ring
  have he₄:p.j≤9*J:=by unfold J;linarith only [h.stock.2]
  linarith only [ht,hi,hi₁,hi₂,hi₃,hi₄,hi₅,hi₆,hi₇,hi₈,hi₉,he₁,he₂,he₃,he₄]
end Stock
end Edge
end Chambers.Sct.Jump.Fade
