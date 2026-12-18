import SkiesWing261

/-! Inverse times and speeds of the two passages over an ordinate. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies
open FourCycles FourCycles.Perko.Chart FourCycles.Response
variable {c : Perko.Chart} {L : Loop c.field} {ε s : ℝ}

def clock (r : Visits L) (t : ℝ) :=
  (∫ s in r.u r.l..t, c.field.trace (L.z s)) - (1+2*c.q)*u L t

theorem clock_deriv (r : Visits L) (t : ℝ) : HasDerivAt (clock r) (c.damping (y L t)) t := by
  have hc : Continuous (fun t => c.field.trace (L.z t)) := by
    have := L.continuous
    unfold Field.trace Poly.dx Poly.dy
    fun_prop
  refine ((hc.integral_hasStrictDerivAt (r.u r.l) t).hasDerivAt.sub
    ((u_velocity L t).const_mul (1+2*c.q))).congr_deriv ?_
  rw [trace_eq,(u_velocity L t).deriv]
  change _ + (1+2*c.q)*_ - _ = _
  ring

theorem scaled_eq (t : ℝ) : scaled L t = speed c (y L t)*(c.field.eval (L.z t)).2 := by
  have hd : HasDerivAt (y L) (c.field.eval (L.z t)).2 t := (L.ode t).snd
  rw [hd.unique (y_velocity L t),scaled,speed]
  unfold u; field_simp [y_ne_zero L t]

theorem scaled_deriv (t : ℝ) (hn : c.damping (y L t) ≠ 0) :
    HasDerivAt (scaled L) (c.damping (y L t)*(scaled L t-force c (y L t))) t := by
  apply (scaled_velocity L t).congr_deriv
  unfold force u; field_simp;ring

structure Passage (r : Visits L) (ε : ℝ) where
  unit : ε^2=1
  τ : ℝ → ℝ
  cont : Continuous τ
  inv : ∀ x ∈ Icc r.l r.h, y L (τ x)=x
  pos : ∀ x ∈ Ioo r.l r.h, 0 < ε*(c.field.eval (L.z (τ x))).2
  rest : ∀ x, x=r.l ∨ x=r.h → (c.field.eval (L.z (τ x))).2=0

namespace Passage
def rise (r : Visits L) : Passage r 1 :=
  ⟨by norm_num,r.u,r.uc,r.uy,fun x hx => mul_pos zero_lt_one (r.uv x hx),
  fun x hx => hx.elim (fun h => h.symm ▸ r.rest_l) (fun h => h.symm ▸ r.rest_h)⟩

def fall (r : Visits L) : Passage r (-1) :=
  ⟨by norm_num,r.d,r.dc,r.dy,fun x hx => mul_pos_of_neg_of_neg (by norm_num) (r.dv x hx),by
    rintro x (rfl|rfl)
    · rw [r.bottom,L.per];exact r.rest_l
    rw [←r.top];exact r.rest_h⟩

variable {r : Visits L} (p : Passage r ε)
theorem rate (hs : s ∈ Ioo r.l r.h) :
    HasDerivAt p.τ ((c.field.eval (L.z (p.τ s))).2)⁻¹ s := by
  have hd : HasDerivAt (y L) (c.field.eval (L.z (p.τ s))).2 (p.τ s) := (L.ode _).snd
  exact HasDerivAt.of_local_left_inverse p.cont.continuousAt hd (right_ne_zero_of_mul (p.pos _ hs).ne')
    (by filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht; exact p.inv _ ht)
end Passage

namespace Scheme.Wing
variable {r : Visits L} {g : Scheme r} (v : g.Wing) (p : Passage r ε)

def time (t : ℝ) := p.τ (v.X t)
def rate (t : ℝ) := ε*scaled L (v.time p t)
def elapsed (t : ℝ) := ε*(clock r (v.time p t)-clock r (p.τ g.m))

theorem place (hs : s ∈ Icc 0 v.top) : y L (v.time p s)=v.X s := p.inv _ (v.all hs)
theorem moving (hs : v.X s ∈ Ioo r.l r.h) : 0 < v.rate p s := by
  rw [rate,scaled_eq,mul_left_comm]
  exact mul_pos (speed_pos (r.low.trans_le (r.all _).1)) (p.pos _ hs)

theorem halt : v.rate p v.top=0 := by
  rw [rate,scaled_eq,time,p.rest _ v.stop,mul_zero,mul_zero]

theorem time_deriv (hs : s ∈ Ioo 0 v.top) :
    HasDerivAt (v.time p) (c.damping (v.X s)*scaled L (v.time p s))⁻¹ s := by
  rw [scaled_eq,v.place p (Ioo_subset_Icc_self hs),←mul_assoc,mul_inv_rev]
  exact (p.rate (v.mid hs)).comp s (v.dx hs)

theorem equations (hs : s ∈ Ioo 0 v.top) :
    HasDerivAt (fun t => v.rate p t^2/2) (ε*v.rate p s-force c (v.X s)) s ∧
      HasDerivAt (v.elapsed p) (1/v.rate p s) s := by
  have hy := v.place p (Ioo_subset_Icc_self hs)
  have hn := g.DN (v.all (Ioo_subset_Icc_self hs)) (v.off ⟨hs.1,hs.2.le⟩)
  have hr := (v.moving p (v.mid hs)).ne'
  have heps : ε ≠ 0 := left_ne_zero_of_mul hr
  have hv : scaled L (v.time p s) ≠ 0 := right_ne_zero_of_mul hr
  have hd := v.time_deriv p hs
  have hh := (scaled_deriv _ (hy.symm ▸ hn)).comp s hd
  have hc := (clock_deriv r _).comp s hd
  rw [hy] at hh hc
  constructor
  · apply (((hh.const_mul ε).pow 2).div_const 2).congr_deriv
    simp only [rate,comp_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    field_simp
    linear_combination -force c (v.X s)*p.unit
  apply ((hc.sub_const (clock r (p.τ g.m))).const_mul ε).congr_deriv
  unfold rate; field_simp; exact p.unit

end Scheme.Wing
end Chambers.Skies
