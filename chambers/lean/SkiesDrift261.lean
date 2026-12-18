import SkiesTrap261

/-! Comparison of reduced velocities at fixed scaled transverse
velocity. Increasing the other extreme abscissa decreases J. -/
open Set Filter Function
noncomputable section
namespace Chambers.Skies
structure Drift where
  k : ℝ
  w : ℝ
  q : ℝ
  s : ℝ

namespace Drift
variable (d : Drift)
structure Good (p : ℝ) : Prop where
  hk : 1<d.k
  hw : 0<d.w
  hp : 0<p
  hq : 0<d.w+d.q
  hs : 0<d.w+d.s
  h₁ : d.q<p
  h₂ : d.s<p

def beta := d.k*(d.w-d.q-d.s)
def N (p : ℝ) := (d.k+1)*p+d.beta
def D (X p : ℝ) := (2*d.k+1)*X^2+(d.k*p-d.beta)*X-p*d.N p
def H (X p : ℝ) := Real.sqrt (X+p)
def J (X V p : ℝ) := d.D X p/(X*H X p)+(d.k+X/(2*(X+p)))*V
def slope (X V p : ℝ) :=
  -(X+2*(d.k+1)*p+d.N p+X^2*V/(H X p)^3)/(2*X*H X p)

variable {X V p P : ℝ}
theorem H_sq (h : 0≤X+p) : (H X p)^2=X+p := Real.sq_sqrt h
theorem H_pos (h : 0<X+p) : 0<H X p := Real.sqrt_pos.mpr h

theorem changeJ (hx : 0<X) (hp : 0<p) : HasDerivAt (d.J X V) (d.slope X V p) p := by
  have hy := add_pos hx hp
  have hH := H_pos hy
  have hi := hasDerivAt_id' p
  have hn := ((hi.const_mul (d.k+1)).add_const d.beta)
  have hu := ((((hi.const_mul d.k).sub_const d.beta).mul_const X).const_add ((2*d.k+1)*X^2)).sub (hi.mul hn)
  have hz := hi.const_add X
  have hd := ((hz.sqrt hy.ne').const_mul X)
  have hf := (hasDerivAt_const p X).div (hz.const_mul 2) (mul_ne_zero two_ne_zero hy.ne')
  apply ((hu.div hd (mul_ne_zero hx.ne' hH.ne')).add ((hf.const_add d.k).mul_const V)).congr_deriv
  change (((d.k*1*X-(1*d.N p+p*((d.k+1)*1)))*(X*H X p)-d.D X p*(X*(1/(2*H X p))))/(X*H X p)^2+
    (0*(2*(X+p))-X*(2*1))/(2*(X+p))^2*V)=_
  unfold slope
  rw [←H_sq hy.le]
  field_simp [hH.ne',hx.ne']
  unfold D N
  ring_nf
  rw [show H X p ^ 3 = (X+p) * H X p by rw [←H_sq hy.le];ring]
  ring

namespace Good
variable {d} (h : d.Good p)
include h

theorem up (hp : p≤P) : d.Good P := ⟨h.hk,h.hw,h.hp.trans_le hp,h.hq,h.hs,h.h₁.trans_le hp,h.h₂.trans_le hp⟩

theorem slope_neg (hx : 0<X) (hv : -(H X p)^3≤X*V) : d.slope X V p<0 := by
  have hH := H_pos (add_pos hx h.hp)
  have hd : 0 < 2*(d.k+1)*p+d.N p := by
    unfold N beta
    have hk := zero_lt_one.trans h.hk
    linarith only [mul_pos hk (sub_pos.mpr h.h₁),mul_pos hk (sub_pos.mpr h.h₂),mul_pos hk h.hw,mul_pos hk h.hp,h.hp]
  have ha : -X≤X^2*V/(H X p)^3 := by
    apply (le_div_iff₀ (pow_pos hH 3)).mpr
    linarith only [mul_le_mul_of_nonneg_left hv hx.le]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (by linarith only [hd,ha])) (mul_pos (by positivity) hH)

theorem damp (hx : 0<X) (hv : -(H X p)^3≤X*V) (hu : p≤P) : d.J X V P≤d.J X V p := by
  have hd (q : ℝ) (hq : p≤q) := d.changeJ (V:=V) hx (h.hp.trans_le hq)
  have hf : AntitoneOn (d.J X V) (Ici p) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) (fun _ ht=>(hd _ ht).continuousAt.continuousWithinAt)
    · exact fun _ ht=>(hd _ (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro t ht
    have hp : p≤t := interior_subset ht
    rw [(hd _ hp).deriv]
    have hg : H X p ≤ H X t := Real.sqrt_le_sqrt (add_le_add_right hp X)
    have hg' := pow_le_pow_left₀ (H_pos (add_pos hx h.hp)).le hg 3
    exact ((h.up hp).slope_neg hx ((neg_le_neg hg').trans hv)).le
  exact hf (show p∈Ici p from mem_Ici.mpr le_rfl) hu hu

end Good
end Drift
end Chambers.Skies