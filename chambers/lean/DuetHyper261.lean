import TiltNode261

/-! A chart for two specified roots of the equilibrium quartic.
The residual monic quadratic has coefficients r,s. -/
open Set
noncomputable section
namespace Chambers.Duet.Hyper
open Chambers.Affine Chart
structure Data where
  k : ℝ
  x : ℝ
  y : ℝ
  a : ℝ
  r : ℝ
  s : ℝ

namespace Data
variable (w : Data)
def Q (t : ℝ) := t^2+w.r*t+w.s
def gap := w.r^2-4*w.s
def p := pt w.a w.x
def q := pt w.a w.y
def d := w.k*(w.r-w.x-w.y)
def j := w.k*(w.s-(w.x+w.y)*w.r+w.x*w.y)
def e := w.k*((w.x+w.y)*w.s-w.x*w.y*w.r)/w.a
def c := w.k*w.x*w.y*w.s/w.a^2
def make := rect w.j w.d w.e w.k 0 w.c w.a

structure Setup : Prop where
  hk : 0 < w.k
  hx : w.x ≠ 0
  hy : w.y ≠ 0
  hn : w.y ≠ w.x
  ha : w.a ≠ 0

theorem rectangular : Rect w.make := by simp [make,rect,Rect]
theorem param : w.make 6 = w.a := rfl

variable {w}
theorem Setup.poly (h : Setup w) (t : ℝ) :
    quartic w.make t = w.k*(t-w.x)*(t-w.y)*w.Q t := by
  rw [make,rect_q]
  unfold d e j c Q
  field_simp [h.ha]
  ring

theorem Setup.der (h : Setup w) (t : ℝ) :
    derivQ w.make t = w.k*((2*t-w.x-w.y)*w.Q t+(t-w.x)*(t-w.y)*(2*t+w.r)) := by
  simp [derivQ,make,rect,d,e,j,Q,h.ha]
  ring

theorem Setup.roots (h : Setup w) : w.p ∈ zeros w.make ∧ w.q ∈ zeros w.make := by
  constructor
  · apply (w.rectangular.root h.hx).mpr; simp [h.poly]
  apply (w.rectangular.root h.hy).mpr; simp [h.poly]

theorem Setup.dp (h : Setup w) :
    w.x*det w.make w.p = w.k*(w.x-w.y)*w.Q w.x := by
  have he := w.rectangular.determinant h.hx (by simp [h.poly])
  rw [h.der,w.param] at he
  unfold p
  linarith only [he]

theorem Setup.dq (h : Setup w) :
    w.y*det w.make w.q = w.k*(w.y-w.x)*w.Q w.y := by
  have he := w.rectangular.determinant h.hy (by simp [h.poly])
  rw [h.der,w.param] at he
  unfold q
  linarith only [he]

theorem Setup.ny (h : Setup w) : w.q.2 ≠ w.p.2 := by
  change -w.a/w.y ≠ -w.a/w.x
  intro he
  rw [div_eq_div_iff h.hy h.hx] at he
  exact h.hn (mul_left_cancel₀ (neg_ne_zero.mpr h.ha) he.symm)

theorem Setup.same (h : Setup w) : 0 < (w.x*w.y)*(w.p.2*w.q.2) := by
  have he : (w.x*w.y)*(w.p.2*w.q.2) = w.a^2 := by
    unfold p q pt
    field_simp [h.hx,h.hy]
  rw [he]; exact sq_pos_of_ne_zero h.ha

end Data
variable {f : Coeff} {p q : Plane}
open Data

def data (f : Coeff) (p q : Plane) : Data :=
  ⟨f 3,p.1,q.1,f 6,f 1/f 3+p.1+q.1,f 5*(f 6)^2/(f 3*p.1*q.1)⟩

theorem frame (h : Pair f p q) (hf : Form f) (ha : f 6 ≠ 0) :
    Setup (data f p q) ∧ (data f p q).p = p ∧ (data f p q).q = q := by
  obtain ⟨hx,hp⟩ := hf.1.point h.source.1 ha
  obtain ⟨hy,hq⟩ := hf.1.point h.sink.1 ha
  have hn : q.1 ≠ p.1 := fun he => h.distinct (hq.trans ((congrArg (pt (f 6)) he).trans hp.symm))
  have hk : 0 < f 3 := hf.2.elim (fun h => h.1) (fun h => zero_lt_one.trans h.1)
  exact ⟨⟨hk,hx,hy,hn,ha⟩,hp.symm,hq.symm⟩

theorem unshift (h : Pair f p q) (hf : Form f) (ha : f 6 ≠ 0) :
    Tilt.move (data f p q).make (f 4) = f := by
  let w := data f p q
  obtain ⟨hw,hp,hq⟩ := frame h hf ha
  change Setup w at hw
  have h₁ : w.d = f 1 := by unfold d w data; field_simp [show f 3 ≠ 0 from hw.hk.ne']; ring
  have h₂ : w.c = f 5 := by
    unfold c w data
    field_simp [ha,show f 3 ≠ 0 from hw.hk.ne',show p.1 ≠ 0 from hw.hx,show q.1 ≠ 0 from hw.hy]
  have he (z : Plane) (he : vel w.make z = 0) (hv : vel f z = 0) :
      w.j+f 4*f 6-f 0+(w.e-f 2)*z.2 = 0 := by
    have hz := hf.1.xy hv
    rw [make,rect_vel,h₁,h₂,show w.k=f 3 from rfl] at he
    have hL := congrArg Prod.fst he
    have hR := congrArg Prod.fst hv
    simp only [vel,hom,Prod.fst_zero] at hL hR
    linear_combination hL-hR+f 4*hz
  have hs := he _ hw.roots.1 (by rw [hp]; exact h.source.1)
  have ht := he _ hw.roots.2 (by rw [hq]; exact h.sink.1)
  have h₃ : w.e = f 2 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (w.e-f 2)*(w.q.2-w.p.2) = 0 by linarith only [hs,ht])).resolve_right
    exact sub_ne_zero.mpr hw.ny
  rw [h₃,sub_self,zero_mul,add_zero] at hs
  have h₄ := sub_eq_zero.mp hs
  change Tilt.move w.make (f 4) = f
  rw [Tilt.spec w.rectangular]
  obtain ⟨a,b,c,d,e⟩ := hf.1
  funext i
  fin_cases i <;> simp [make,rect,show w.k=f 3 from rfl,show w.a=f 6 from rfl,h₁,h₂,h₃,h₄,a,b,c,d,e]

end Chambers.Duet.Hyper
