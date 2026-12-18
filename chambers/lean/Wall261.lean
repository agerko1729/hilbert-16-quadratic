import Flux261
import SectorMark261
import PivotRound261

/-! Relative divergence in secant coordinates. When s=l the
linear term of T is canceled by differentiating sY along the
flow. Both remaining quadratic terms have a fixed sign. -/
open Filter Function Set
open scoped Topology
noncomputable section
namespace Chambers.Wall
open Chambers.Affine

structure Params where
  d : ℝ
  k : ℝ
  h : ℝ
  l : ℝ
  u : ℝ

def form (p : Params) : Coeff := ![0,0,p.d,0,-p.k,0,0,-1,p.h,1,p.l,p.u]
def R (p : Params) (v : Plane) := p.d-p.k*v.1
def T (p : Params) (v : Plane) := p.h+p.l*v.1
def factor (p : Params) (s : ℝ) := (2*p.u-p.k+s*(p.h+p.l*p.d/p.k))/p.k
def density (p : Params) (s : ℝ) (v : Plane) :=
  Real.exp (factor p s * Real.log (R p v) + s * (v.2 + (p.l/p.k)*v.1))
def force (p : Params) (s : ℝ) (v : Plane) := density p s v • vel (form p) v

variable {p : Params} {s : ℝ} {x z : Plane}

theorem motion (p : Params) (x : Plane) : vel (form p) x =
    (R p x * x.2, x.1*(x.1-1)+T p x*x.2+p.u*x.2^2) := by
  ext <;> simp [form,vel,hom,R,T] <;> ring

theorem smooth (hr : R p x ≠ 0) : ContDiffAt ℝ 1 (force p s) x := by
  unfold force density vel hom
  have h : ContDiffAt ℝ 1 (fun v => Real.log (R p v)) x := by
    apply ContDiffAt.log _ hr
    unfold R; fun_prop
  fun_prop

theorem diff (hr : R p x ≠ 0) (v : Plane) :
    fderiv ℝ (force p s) x v =
    density p s x • Lyap.homD (form p) (x,1) (v,0) +
    (density p s x * (factor p s * (-p.k*v.1/R p x) + s*(v.2+p.l/p.k*v.1))) • vel (form p) x := by
  let y := Flux.ray x v
  have ho : y 0 = x := by simp [y,Flux.ray]
  have h : HasDerivAt y v 0 := Flux.ray_deriv _ _ _
  have a : HasDerivAt (fun t => (y t).1) v.1 0 := h.fst
  have b : HasDerivAt (fun t => (y t).2) v.2 0 := h.snd
  have hh : HasDerivAt (R p ∘ y) (-p.k*v.1) 0 :=
    ((a.const_mul p.k).const_sub p.d).congr_deriv (by ring)
  have hj := ((hh.log (by simpa [ho] using hr)).const_mul (factor p s)).add
    ((b.add (a.const_mul (p.l/p.k))).const_mul s)
  have hk := Lyap.hom_rate (form p) (h.prodMk (hasDerivAt_const 0 (1:ℝ)))
  have hd := ((smooth (s:=s) (ho.symm ▸ hr)).differentiableAt one_ne_zero).hasFDerivAt
  have he := (hd.comp_hasDerivAt 0 h).unique (hj.exp.smul hk)
  simpa only [ho,comp_apply,Pi.mul_apply,Pi.add_apply,density,vel] using he

theorem divergence (hr : R p x ≠ 0) (hk : p.k ≠ 0) :
    Flux.div (force p s) x = density p s x * (T p x+s*(x.1*(x.1-1)+p.u*x.2^2)) := by
  rw [Flux.div,Flux.trace,diff hr,diff hr,motion]
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_add,Prod.snd_add,Lyap.homD]
  simp [form,factor]
  field_simp
  unfold T R
  ring

structure Blocked (p : Params) : Prop where
  d : 0 < p.d
  k : p.k ≠ 0
  h : 0 < p.h
  u : 0 ≤ p.u
  l : 0 ≤ p.l ∨ (p.d < p.k ∧ 0 < p.h+p.l)

theorem Blocked.div_pos (h : Blocked p) (hr : 0 < R p x) :
    0 < Flux.div (force p (max p.l 0)) x := by
  rw [divergence hr.ne' h.k]
  apply mul_pos (Real.exp_pos _)
  by_cases hl : 0 ≤ p.l
  · rw [max_eq_left hl]
    unfold T
    linarith only [h.h,mul_nonneg hl (sq_nonneg x.1),mul_nonneg hl (mul_nonneg h.u (sq_nonneg x.2))]
  obtain ⟨hk,ht⟩ := h.l.resolve_left hl
  have hx : x.1 < 1 := by
    unfold R at hr
    exact lt_of_mul_lt_mul_left (show p.k*x.1 < p.k*1 by linarith) (h.d.trans hk).le
  rw [max_eq_right (le_of_not_ge hl),zero_mul,add_zero]
  unfold T
  linarith [mul_lt_mul_of_neg_left hx (lt_of_not_ge hl)]

end Chambers.Wall
