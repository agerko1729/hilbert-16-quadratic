import CoveRoot261

/-! The weak-focus equation becomes a single
    polynomial identity after the opposite double root
    has been factored out. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Cove
open FourCycles
variable {v:Site} {m:Plane} {p:Params} {z:ℝ}
open Confinement
def price (p:Params) (z:ℝ):=(2*p.q*p.A*p.t^2-((p.A-1)*p.t+p.q*p.t^2)*z)/z^3
def bell (p:Params) (z:ℝ):=p.q*(gap p z+(2-chi p z)*z)-(1+rho p*chi p z)*gap p z
def row (p:Params):=p.β*(1-p.q-p.q*p.A)-(1+p.A)^2*((1-p.q)*p.C+p.q*(1+p.q)*p.t^2)
def Split (p:Params) (z:ℝ):=p.C=price p z ∧ p.e+p.A*p.C=2*p.C*z-tail p z
theorem Seam.split (h:Seam p z):Split p z:=
  ⟨(eq_div_iff (pow_ne_zero _ h.pos.ne')).mpr h.coefficients.1,h.coefficients.2⟩
theorem Split.cubic (h:Split p z) (hz:0<z) (y:ℝ):Remainder p y=(y+z)^2*(p.C*y-tail p z):=by
  unfold Remainder;rw [h.2,h.1];unfold price tail;field_simp;ring
theorem Split.beta (h:Split p z) (hz:0<z) (hq:0<p.q) (hp:0<p.A) (ha:p.α=0):
    p.β=(1-z)^2*(p.C+tail p z):=by
  have he:=factor hp hq ha (-1)
  rw [h.cubic hz,Rpoly_eq _ (by norm_num)] at he
  unfold Params.β;apply (div_eq_iff (by positivity)).mpr
  linear_combination he
theorem row_eq (hq:0<p.q) (hi:p.q<1/3) (ha:0<p.A):row p=0 ↔ p.θ=p.β*p.f p.p:=by
  have hk:0<p.k:=by unfold Params.k;linarith only [hi]
  have he:(p.β*p.f p.p-p.θ)*((1+p.A)^2*p.k)=row p:=by
    rw [Saddle.theta_eq]
    unfold Params.f Params.p Params.γ row
    field_simp
    unfold Params.k;ring
  rw [←he,mul_eq_zero,or_iff_left (by positivity),sub_eq_zero,eq_comm]
theorem Split.criterion (h:Split p z) (hz:0<z) (hq:0<p.q) (hp:0<p.A) (ha:p.α=0):
    row p=0 ↔ bell p z=0:=by
  have he:row p=bell p z*(-(1+p.A)*(p.A+z)*p.t^2/z^3):=by
    unfold row
    rw [h.beta hz hq hp ha,h.1]
    unfold price tail bell chi rho gap Params.t
    field_simp;ring
  have ht:0<p.t:=by unfold Params.t;positivity
  rw [he,mul_eq_zero,or_iff_left (by exact div_ne_zero (mul_ne_zero (mul_ne_zero (by linarith) (by positivity)) (by positivity)) (by positivity))]
theorem bell_eq (hq:0<p.q) (hp:0<p.A) (z:ℝ):
    (1-2*rho p)*(1-chi p z)*z-(3*rho p-(1-2*rho p)*rho p*chi p z)*gap p z=2*rho p*bell p z:=by
  unfold bell gap chi rho Params.t;field_simp;ring
theorem gap_eq (hq:0<p.q) (z:ℝ):p.A*(1-chi p z)=gap p z+z:=by
  unfold chi gap Params.t;field_simp;ring
theorem price_eq (hq:0<p.q) (hz:0<z):price p z*z^3=(p.q*z-gap p z)*p.t^2:=by
  unfold price gap Params.t;field_simp;ring
theorem star_iff (hq:0<p.q) (ha:0<p.A):p.pStar<p.p ↔ rho p<1/5:=by
  rw [Fade.star ha hq,Fade.start,rho,div_lt_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  rw [Params.t,←one_div,div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith only [h]
namespace Seam
variable (h:Seam p z)
include h
theorem ring_eq:bell p z=0:=(h.split.criterion h.pos h.q h.wall.apos h.wall.zero).mp
  ((row_eq h.q h.wall.hi h.wall.apos).mpr h.wall.cubic)
theorem width:rho p∈Ioo 0 (1/5):=⟨div_pos h.tpos (add_pos one_pos h.wall.apos),(star_iff h.q h.wall.apos).mp h.wall.star⟩
theorem exterior:0<chi p z:=div_pos (sub_pos.mpr h.small) h.tpos
theorem hole:0<gap p z:=by
  have hy:chi p z<2:=by
    unfold chi Params.t
    rw [div_inv_eq_mul]
    linarith only [mul_pos h.pos h.den,h.wall.hi]
  have he:=h.ring_eq
  unfold bell at he
  have hd:0<1+rho p*chi p z-p.q:=by linarith only [mul_pos h.width.1 h.exterior,h.wall.hi]
  apply pos_of_mul_pos_right _ hd.le
  linarith only [he,mul_pos h.q (mul_pos (sub_pos.mpr hy) h.pos)]
theorem interior:chi p z<1:=by
  have he:=gap_eq h.q z
  exact sub_pos.mp (pos_of_mul_pos_right (he.symm ▸ add_pos h.hole h.pos) h.wall.apos.le)
end Seam
end Chambers.Sct.Jump.Shoal.Cove
