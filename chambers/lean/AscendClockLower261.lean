/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import PositiveTests261
import FourCycles.PositiveChart
import FourCycles.SaddleFlight

/-! A polynomial lower estimate for a neutral period in the presence
of an opposite mixed circuit. No saddle return map is assumed. -/
open Set FourCycles
namespace ChamberMixed
noncomputable section

/-- The coefficient bounds used at the simultaneous event. -/
structure Box (p : Params) : Prop where
  qpos : 1/2 < p.q
  qtop : p.q < 1
  ratio : (1-p.q)/p.q ≤ 51/100
  pos : 0 < p.A
  neg : p.C ≤ 0
  const : (1-p.q)*((1+2*p.q)^2/(1+p.q)*p.j-(1-p.A)^2) ≤ 3
  lin : (1-p.q)*((1+2*p.q)^2/(1+p.q)*p.e-2*(1-p.A))*p.A ≤ 1/3

def c (p : Params) := 1+2*p.q
def m (p : Params) := (1-p.q)/p.q
def t (p : Params) := m p ^ 2
def v (p : Params) := t p ^ 2 / 2
def w (p : Params) := p.q^2 * v p ^ 2 / (1-p.q)
def B (p : Params) := 1 + v p * c p * p.A + (v p + w p / 3) / t p

theorem const_test {p : Params} (h : Box p) :
    0 < v p * (1-t p) - t p^2/4 - w p * (3+t p/3) := by
  have hq : 0 < p.q := by linarith only [h.qpos]
  have hk := sub_pos.mpr h.qtop
  have hm : 0 < m p := div_pos hk hq
  have hM : m p ≤ 51/100 := h.ratio
  have ht : t p ≤ (51/100)^2 := pow_le_pow_left₀ hm.le hM 2
  have hp : 0 < t p := sq_pos_of_pos hm
  have hu : m p ^ 3 * p.q * (3+t p/3) ≤
      (51/100 : ℝ)^3 * 1 * (3+(51/100)^2/3) := by
    gcongr
    exact h.qtop.le
  have hz : 0 < 1 - 2*t p - m p^3*p.q*(3+t p/3) := by linarith only [ht,hu]
  have he : v p * (1-t p) - t p^2/4 - w p * (3+t p/3) =
      t p^2/4*(1-2*t p-m p^3*p.q*(3+t p/3)) := by
    dsimp [w,v,t,m]
    field_simp
    ring
  rw [he]
  positivity

private theorem algebra {q A c t v w X z G R S : ℝ} (hz : 0 ≤ z)
    (hA : 0 < A) (ht : 0 < t) (hv : 0 < v) (hw : 0 < w)
    (hs : w*(1-q) = q^2*v^2) (ht' : (1+q)*t ≤ 1)
    (hm : 0 < v*(1-t)-t^2/4-w*(3+t/3))
    (hG : G = z^2-t*z)
    (hR : 2*q*X*(z-t/2) = 1-z + A*(1-(1+q)*t)*z -c*A*G + R)
    (hS : (1-q)*(X^2+S) ≤ 3+z/3) :
    v * R + (q^2*v^2) * S < (1+v*c*A+(v+w/3)/t)*G := by
  have bound : z ≤ t + G/t := by
    rw [hG]
    apply (sub_le_iff_le_add').mp
    apply (le_div_iff₀ ht).mpr
    nlinarith only [sq_nonneg (z-t)]
  have ha := mul_nonneg (mul_nonneg hA.le (sub_nonneg.mpr ht')) hz
  have h₁ : v*(1-z-c*A*G+R) ≤ 2*q*v*X*(z-t/2) := by
    rw [show 2*q*v*X*(z-t/2) = v*(2*q*X*(z-t/2)) by ring,hR]
    gcongr
    linarith
  have h₂ := mul_le_mul_of_nonneg_left hS hw.le
  rw [←mul_assoc,hs] at h₂
  have h₃ := mul_le_mul_of_nonneg_left bound (show 0 ≤ v+w/3 by positivity)
  simp only [div_eq_mul_inv] at h₃ ⊢
  nlinarith only [sq_nonneg (z-t/2-q*v*X),hG,hm,h₁,h₂,h₃]

def Z (p : Params) (z : Plane) := z.2/p.A
def X (p : Params) (z : Plane) := c p * z.1 + 1-p.A
def G (p : Params) (z : Plane) := Z p z ^ 2 - t p * Z p z

def R (p : Params) (z : Plane) :=
  -c p * ((p.field.eval z).2/p.A-p.field.trace z * Z p z) - p.q * t p * p.field.trace z

def S (p : Params) (z : Plane) :=
  c p^2/(1+p.q)*((p.field.eval z).1-p.field.trace z*z.1) - 2*(1-p.A)*p.field.trace z

private theorem trace_formula (p : Params) (z : Plane) :
    p.field.trace z = c p*z.1+1-p.A+z.2 := by
  simp only [Field.trace,Params.field,Poly.dx,Poly.dy,c]
  ring

private theorem cross {p : Params} (h : Box p) (z : Plane) :
    2*p.q*X p z*(Z p z-t p/2) = 1 - Z p z + p.A*(1-(1+p.q)*t p)*Z p z -
      c p*p.A*G p z + R p z := by
  have hq : 0 < p.q := by linarith only [h.qpos]
  have ha := h.pos
  unfold X G R Z
  rw [trace_formula,Params.field_eval]
  dsimp [c]
  field_simp
  ring

private theorem energy {p : Params} (h : Box p) (z : Plane) (hy : 0 ≤ z.2) :
    (1-p.q)*(X p z ^ 2 + S p z) ≤ 3 + Z p z / 3 := by
  have hq : 0 < p.q := by linarith only [h.qpos]
  have hk := sub_pos.mpr h.qtop
  have ha := h.pos
  have hd : (1-p.q)*(X p z ^ 2 + S p z) =
      (1-p.q)*(c p^2/(1+p.q)*p.j-(1-p.A)^2)+
      ((1-p.q)*(c p^2/(1+p.q)*p.e-2*(1-p.A))*p.A)*Z p z+
      ((1-p.q)*c p^2/(1+p.q)*z.2^2)*p.C := by
    unfold X S Z
    rw [trace_formula,Params.field_eval]
    dsimp [c]
    field_simp
    ring
  rw [hd]
  have hf := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ (1-p.q)*c p^2/(1+p.q)*z.2^2 by positivity) h.neg
  have he := mul_le_mul_of_nonneg_right h.lin (show 0 ≤ Z p z by unfold Z; positivity)
  unfold c at hf ⊢
  linarith only [hf,he,h.const]

theorem square_test {p : Params} (h : Box p) (z : Plane) (hy : 0 ≤ z.2) :
    v p * R p z + (p.q^2 * v p^2) * S p z < B p * G p z := by
  have hq : 0 < p.q := by linarith only [h.qpos]
  have hk := sub_pos.mpr h.qtop
  have hm : 0 < m p := div_pos hk hq
  have ht : 0 < t p := sq_pos_of_pos hm
  have hv : 0 < v p := by unfold v; positivity
  have hw : 0 < w p := by unfold w; positivity
  have h₁ : t p ≤ (51/100 : ℝ)^2 := pow_le_pow_left₀ hm.le h.ratio 2
  have hd : (1+p.q)*t p ≤ 1 := by
    nlinarith only [h₁,mul_pos ht hk]
  exact algebra (div_nonneg hy h.pos.le) h.pos ht hv hw (div_mul_cancel₀ _ hk.ne')
    hd (const_test h) rfl (cross h z) (energy h z hy)

def M (p : Params) := p.A^2*(1+p.A*t p)/B p
def factor (p : Params) := p.q^2/(2*p.q-1)

/-- The primitive whose weighted derivative is subtracted. -/
def primitive (p : Params) (z : Plane) :=
  factor p * (z.2^2 + M p * (v p * (-c p * Z p z + p.q*t p) +
    p.q^2*v p^2*(c p^2/(1+p.q)*z.1 + 2*(1-p.A))))

def derivative (p : Params) (z : Plane) :=
  factor p * (2*z.2*(p.field.eval z).2 - z.2^2*p.field.trace z +
    M p * (v p * R p z + (p.q^2 * v p^2)* S p z))

def desired (p : Params) (z : Plane) :=
  p.A*z.2*(1+z.2) - p.q^2*z.2*(p.field.eval z).2

private theorem B_pos {p : Params} (h : Box p) : 0 < B p := by
  have hq : 0 < p.q := by linarith only [h.qpos]
  have hk := sub_pos.mpr h.qtop
  have ha := h.pos
  unfold B w v t m c
  positivity

/-- The comparison is pointwise on the full positive half-plane. -/
theorem lower {p : Params} (h : Box p) (z : Plane) (hy : 0 ≤ z.2) :
    derivative p z < desired p z := by
  have hq : 0 < p.q := by linarith only [h.qpos]
  have hq' : 0 < 2*p.q-1 := by linarith only [h.qpos]
  have hk := sub_pos.mpr h.qtop
  have hB := B_pos h
  have ha := h.pos
  have hT : 0 ≤ t p := sq_nonneg _
  have hM : 0 < M p := by unfold M;positivity
  have hf : 0 < factor p := by unfold factor;positivity
  have h₁ := mul_lt_mul_of_pos_left (square_test h z hy) hM
  have h₂ : z.2*(1+z.2)*(z.2-p.A*t p) =
      M p * (B p * G p z) + z.2*(z.2-p.A*t p)^2 := by
    unfold M G Z
    field_simp
    ring
  have h₃ : M p * (v p * R p z + (p.q^2 * v p^2) * S p z) <
      z.2*(1+z.2)*(z.2-p.A*t p) := by
    rw [h₂]
    exact h₁.trans_le (le_add_of_nonneg_right (mul_nonneg hy (sq_nonneg _)))
  have he : desired p z = factor p *
      (2*z.2*(p.field.eval z).2 - z.2^2*p.field.trace z + z.2*(1+z.2)*(z.2-p.A*t p)) := by
    unfold desired factor t m
    rw [trace_formula,Params.field_eval]
    dsimp [c]
    have hn : p.q*2-1 ≠ 0 := by linarith only [hq']
    field_simp [hn,hq'.ne']
    ring
  rw [he,derivative]
  exact mul_lt_mul_of_pos_left (add_lt_add_right h₃ _) hf

/-- The opposite graph bound is the complementary completed square. -/
theorem opposite {q A y : ℝ} (hq : 1/2 < q) (ha : 0 < A) (hy : y ≤ 0) :
    0 < (2*q-1)/(A-y) - y/(A-y)^2 ∧
        (2*q-1)/(A-y) - y/(A-y)^2 ≤ q^2/A := by
  have hs : 0 < A-y := by linarith
  constructor
  · have h := div_pos (show 0 < 2*q-1 by linarith) hs
    have hh := div_nonpos_of_nonpos_of_nonneg hy (sq_nonneg (A-y))
    linarith
  · apply sub_nonneg.mp
    have hp : q^2/A - ((2*q-1)/(A-y) - y/(A-y)^2) =
        (q*(A-y)-A)^2 / (A*(A-y)^2) := by field_simp; ring
    rw [hp]
    positivity

def weight {p : Params} (L : Loop p.field) (s : ℝ) :=
  Real.exp (-(∫ u in 0..s, p.field.trace (L.z u)))

private theorem dweight {p : Params} (L : Loop p.field) (s : ℝ) :
    HasDerivAt (weight L) (weight L s * -p.field.trace (L.z s)) s := by
  have hc : Continuous (fun u => p.field.trace (L.z u)) := by
    have := L.continuous
    unfold Field.trace Poly.dx Poly.dy
    fun_prop
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).neg.exp

private theorem dprim {p : Params} (L : Loop p.field) (s : ℝ) :
    HasDerivAt (fun x => weight L x * primitive p (L.z x))
      (weight L s * derivative p (L.z s)) s := by
  have hx : HasDerivAt (fun x => (L.z x).1) (p.field.eval (L.z s)).1 s := by
    simpa using (L.ode s).hasFDerivAt.fst.hasDerivAt
  have hy : HasDerivAt (fun x => (L.z x).2) (p.field.eval (L.z s)).2 s := by
    simpa using (L.ode s).hasFDerivAt.snd.hasDerivAt
  have hr := ((((hy.div_const p.A).const_mul (-c p)).add_const (p.q*t p)).const_mul (v p))
  have hs := (((hx.const_mul (c p^2/(1+p.q))).add_const (2*(1-p.A))).const_mul
    (p.q^2*v p^2))
  have h := (dweight L s).mul (((hy.pow 2).add ((hr.add hs).const_mul (M p))).const_mul (factor p))
  convert! h using 1
  dsimp only [primitive,derivative,R,S,Z,Pi.add_apply,Pi.mul_apply,Pi.pow_apply]
  ring

/-- Strict pressure comparison on one physical periodic solution. -/
theorem positive_integral {p : Params} (h : Box p) (L : Loop p.field)
    (hy : ∀ s, 0 < (L.z s).2) (hn : (∫ s in 0..L.T, p.field.trace (L.z s)) = 0) :
    0 < ∫ s in 0..L.T, weight L s * desired p (L.z s) := by
  let f (s : ℝ) := weight L s * desired p (L.z s)
  have hc : Continuous f := by
    have hw : Continuous (weight L) := continuous_iff_continuousAt.mpr
      (fun x => (dweight L x).continuousAt)
    have := L.continuous
    unfold f desired Field.eval Poly.eval
    fun_prop
  let g (s : ℝ) := (∫ u in 0..s,f u) - weight L s * primitive p (L.z s)
  have hd (s : ℝ) : HasDerivAt g (f s - weight L s * derivative p (L.z s)) s :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).sub (dprim L s)
  have hh := Excursion.rises L.pos
    ((continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt).continuousOn) (by
      intro s _
      rw [(hd s).deriv]
      exact sub_pos.mpr (mul_lt_mul_of_pos_left (lower h (L.z s) (hy s).le) (Real.exp_pos _)))
  have he : weight L L.T = weight L 0 := by simp [weight,hn]
  have hp : L.z L.T = L.z 0 := by simpa using L.per 0
  unfold g at hh
  rw [hp,he,intervalIntegral.integral_same] at hh
  exact (sub_lt_sub_iff_right _).mp hh

/-- Necessary reference-level test for the opposite circuit. Here B
is the larger of the two normalized roots of the angular quadratic. -/
def Wall (a : Positive.Profile) (B : ℝ) : Prop :=
  1/2 ≤ B ∧ B ≤ 1 ∧
   (B*a.ρ*a.S ≤ (1+3*a.q)/(1+a.q)*a.A ∨ B*(a.S-a.ρ) ≤ 2*(1-a.A))

theorem wall_bound {a : Positive.Profile} {B : ℝ}
    (h : Wall a B) (hd : 0 < a.d) (hc : ¬a.criterion) :
    a.S < 4 ∨ a.S ≤ 4*(1-a.A)+a.ρ := by
  have hp := a.q_pos
  have ha := a.A_pos
  have hr := a.ρ_pos
  have hS := a.S_pos
  have hgap : a.ρ-a.A < a.S-1 :=
    (le_max_left _ _).trans_lt (lt_of_not_ge hc)
  change 0 < a.ρ-a.A at hd
  obtain ⟨hB,hb,hz | hz⟩ := h
  · left
    have hJ : (1+3*a.q)/(1+a.q) < 2 :=
      (div_lt_iff₀ (by positivity)).mpr (by linarith only [a.q_lt])
    have h₂ : (1/2:ℝ) * a.ρ * a.S < 2*a.A :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB hr.le) hS.le).trans_lt
        (hz.trans_lt (mul_lt_mul_of_pos_right hJ ha))
    nlinarith only [h₂,hd,hr]
  · right
    rcases le_total a.ρ a.S with hg | hg
    · linarith only [hz,mul_le_mul_of_nonneg_right hB (sub_nonneg.mpr hg)]
    · exfalso
      linarith only [hz,mul_le_mul_of_nonpos_right hb (sub_nonpos.mpr hg),hgap,hg]

theorem bounds {p : Params} {a : Positive.Profile} {B : ℝ}
    (hp : p.saddleRange) (ha : Positive.Represents p a) (hd : 0 < a.d)
    {Γ : Orbit} (hu : Γ ⊆ upperHalfPlane) {P : ℝ → ℝ} {r : ℝ}
    (hr : ReturnAt p.field Γ P r) (hn : 1 ≤ deriv P r) (hw : Wall a B) :
    m p < 51/100 ∧ p.A < 6/5 ∧ a.ρ < 12/5 ∧ a.S < 21/5 ∧
      a.ρ-a.S < p.A-1 := by
  obtain ⟨hs,hc,h⟩ := ChamberInputs.positive_source_domain hp ha hd hu hr hn
  rw [One.cutoff_eq ha] at hs
  change (1+2*m p)^2 < a.S at hs
  have hj := wall_bound hw hd hc
  rw [ha.A] at hj
  have hq := ha.q ▸ a.q_pos
  have htop := ha.q ▸ a.q_lt
  have hm : 0 < m p := div_pos (sub_pos.mpr htop) hq
  have hA := hp.1
  have hdom : One.SourceDomain p a := by
    rcases h with h | ⟨hq',_,_,hρ⟩
    · exact h
    change a.ρ < m p at hρ
    have h₂ : 2 ≤ m p := (le_div_iff₀ hq).mpr (by linarith only [hq'])
    exfalso
    rcases hj with hi|hi <;> nlinarith only [hρ,hi,hA,h₂,hs]
  have hrho : a.ρ < 4*p.A+9*m p/64 := by
    rcases le_or_gt p.A (m p) with h₀|h₀
    · have hh := hdom.lower h₀
      change a.ρ < 3/2 * Real.sqrt (m p*p.A) at hh
      apply hh.trans_le
      apply le_of_sub_nonneg
      have hmul := Real.sq_sqrt (mul_nonneg hm.le hA.le)
      apply nonneg_of_mul_nonneg_left _ hm
      nlinarith only [hmul,sq_nonneg (2*Real.sqrt (m p*p.A)-3*m p/8)]
    · have hh := hdom.upper h₀
      linarith only [hm,hA,hh]
  have hb : a.S < 4+9*m p/64 := by rcases hj with hi | hi <;> linarith
  have hsmall : m p < 51/100 := by nlinarith only [hs,hb,hm]
  have hradius : p.A < 6/5 := by
    have hf := hdom.radius
    change p.A < 2*(1+2*m p)/(3+m p) at hf
    exact hf.trans ((div_lt_iff₀ (by positivity)).mpr (by linarith only [hsmall]))
  have hr' : a.ρ < 12/5 := by
    rcases le_or_gt p.A (m p) with h₀|h₀
    · linarith only [hrho,h₀,hsmall]
    · linarith only [hdom.upper h₀,hradius]
  have hc' : a.ρ-a.A < a.S-1 := (le_max_left _ _).trans_lt (lt_of_not_ge hc)
  rw [ha.A] at hc'
  exact ⟨hsmall,hradius,hr',by linarith only [hsmall,hb],by linarith only [hc']⟩

private theorem coeff {p : Params} {a : Positive.Profile}
    (ha : Positive.Represents p a) :
    (1-p.q)*(c p^2/(1+p.q)*p.j-(1-p.A)^2) = p.A +
      (1-p.q)*c p^2/(1+p.q)*a.u*a.ρ*a.S ∧
    (1-p.q)*(c p^2/(1+p.q)*p.e-2*(1-p.A)) = p.A-1 +
      (1-p.q)*c p^2/(1+p.q)*a.u*(a.ρ-a.S) := by
  have hq := ha.q ▸ a.q_pos
  have hk := sub_pos.mpr (ha.q ▸ a.q_lt)
  have hA := ha.A ▸ a.A_pos
  have hx : ∀ z, Positive.correction p z =
      -p.θ*z^2 + ((1+p.q)*(1-2*p.q)*(1-p.A)/((1-p.q)*c p^2)-p.e)*z +
      (1+p.q)*((1-p.A)^2+p.A/(1-p.q))/c p^2-p.j := by
    intro z
    unfold Positive.correction Params.θ Params.α Params.β Params.R Params.k Params.xNull c
    field_simp
    ring
  have hj := (hx 0).symm.trans (ha.correction_eq 0)
  have ha₁ := (hx 1).symm.trans (ha.correction_eq 1)
  have ha₂ := (hx (-1)).symm.trans (ha.correction_eq (-1))
  have he : (1+p.q)*(1-2*p.q)*(1-p.A)/((1-p.q)*c p^2)-p.e=a.u*(a.S-a.ρ) := by
    linarith only [ha₁,ha₂]
  have hc : 0 < c p := by unfold c; positivity
  constructor
  · field_simp at hj ⊢
    linarith only [hj]
  · field_simp at he ⊢
    linarith only [he]

theorem from_wall {p : Params} {a : Positive.Profile} {b : ℝ}
    (hp : p.saddleRange) (ha : Positive.Represents p a) (hd : 0 < a.d)
    (hc : 0 ≤ 1+4*p.k*p.C) {Γ : Orbit} (hu : Γ ⊆ upperHalfPlane)
    {P : ℝ → ℝ} {r : ℝ} (hr : ReturnAt p.field Γ P r) (hn : 1 ≤ deriv P r)
    (hw : Wall a b) : Box p := by
  obtain ⟨hm,hA,hρ,hS,hgap⟩ := bounds hp ha hd hu hr hn hw
  have hq := ha.q ▸ a.q_pos
  have hq' : 1/2 < p.q := by
    have hz := (div_lt_iff₀ hq).mp hm
    linarith only [hz]
  have htop := ha.q ▸ a.q_lt
  have hk := sub_pos.mpr htop
  have hd' := hp.1
  have hc' : 0 < c p := by unfold c; positivity
  have hu' := a.u_pos
  have he : a.u = -p.θ := by
    have h₁ := ha.correction_eq 0
    have h₂ := ha.correction_eq 1
    have h₃ := ha.correction_eq (-1)
    unfold Positive.correction at h₁ h₂ h₃
    linarith only [h₁,h₂,h₃]
  have hneg : p.C < 0 := by
    have hs : 0 < p.q*(1+p.q)/((1-p.q)*(1+2*p.q)^2) := by positivity
    unfold Params.θ Params.k at he
    linarith only [hs,he,hu']
  have hU : (1-p.q)*c p^2*a.u ≤ 1/4 := by
    have hh : 4*(1-p.q)*c p^2*a.u = 1-c p^2*(1+4*p.k*p.C) := by
      rw [he]
      unfold Params.θ c Params.k
      field_simp
      ring
    linarith only [hh,mul_nonneg (sq_nonneg (c p)) hc]
  let M := (1-p.q)*c p^2/(1+p.q)*a.u
  have hMp : 0 < M := by unfold M; positivity
  have hM : M ≤ 1/6 := by
    unfold M
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith only [hU,hq'])
  refine ⟨hq',htop,hm.le,hp.1,hneg.le,?_,?_⟩
  · change (1-p.q)*(c p^2/(1+p.q)*p.j-(1-p.A)^2) ≤ 3
    rw [(coeff ha).1]
    change p.A + M*a.ρ*a.S ≤ 3
    have hr := a.ρ_pos
    have hs := a.S_pos
    calc
      _ ≤ (6/5:ℝ)+1/6*(12/5)*(21/5) := by gcongr
      _ ≤ _ := by norm_num
  · change (1-p.q)*(c p^2/(1+p.q)*p.e-2*(1-p.A))*p.A ≤ 1/3
    rw [(coeff ha).2]
    change (p.A-1+M*(a.ρ-a.S))*p.A ≤ 1/3
    have h₂ : M*(a.ρ-a.S) ≤ (1/6:ℝ)*(1/5) :=
      (mul_le_mul_of_nonneg_left (by linarith only [hA,hgap] : a.ρ-a.S ≤ 1/5) hMp.le).trans
        (mul_le_mul_of_nonneg_right hM (by norm_num))
    calc
      _ ≤ (1/5+(1/6:ℝ)*(1/5))*(6/5) :=
        mul_le_mul (by linarith only [hA,h₂]) hA.le hd'.le (by norm_num)
      _ ≤ _ := by norm_num

/-- The left side is exactly the integrated numerator of the
desired pressure inequality. The wall test is a necessary condition
for a circuit, established by graph comparison in the text. -/
theorem neutral_orbit {p : Params} {a : Positive.Profile} {b : ℝ}
    (ha : Positive.Represents p a) (hd : 0 < a.d)
    (hc : 0 ≤ 1+4*p.k*p.C) {Γ : Orbit} (hu : Γ ⊆ upperHalfPlane)
    {P : ℝ → ℝ} {r : ℝ} (hr : ReturnAt p.field Γ P r) (hn : deriv P r = 1)
    (hw : Wall a b) :
    ∃ L : Loop p.field, range L.z = Γ ∧
      0 < ∫ s in 0..L.T, weight L s * desired p (L.z s) := by
  have hp := p.saddleRange_of_positive (ha.A ▸ a.A_pos) (ha.q ▸ a.q_pos) (ha.q ▸ a.q_lt)
  have hb := from_wall hp ha hd hc hu hr hn.ge hw
  obtain ⟨T,hT,z,hz,hper,hrg,hno,hder⟩ := hr.multiplier
  let L : Loop p.field := ⟨z,hz,⟨T/2,0,hno _ ⟨by linarith,by linarith⟩⟩,T,hT,hper⟩
  refine ⟨L,hrg,positive_integral hb L ?_ ?_⟩
  · exact fun s => hu (hrg ▸ mem_range_self (f := z) s)
  exact Real.exp_injective (hder.symm.trans (hn.trans Real.exp_zero.symm))

open Filter
open scoped Topology

def J (a : Positive.Profile) := (1+3*a.q)/(1+a.q)

/-- Numerator and denominator on the opposite mixed graph. -/
def E (a : Positive.Profile) (b x f : ℝ) :=
  (f-1)*(b-(1-b)*f)*x^2 +
  (b*(a.S-a.ρ)-2*(1-a.A)*f)*x + b*a.ρ*a.S - a.A*J a*f

def D (a : Positive.Profile) (b x f : ℝ) :=
  (a.q+(1-b)*f)*x^2 + (1-a.q)*(1-a.A)*x + (1-a.q)*a.q*a.A/(1+a.q)

/-- Measured hypotheses for one opposite separatrix graph. -/
structure Arc (a : Positive.Profile) (b : ℝ) (f : ℝ → ℝ) : Prop where
  bot : 1/2 < b
  top : b < 1
  left : Tendsto f (𝓝[>] 0) (𝓝 (b*a.ρ*a.S/(a.A*J a)))
  right : Tendsto f atTop (𝓝 1)
  positive : ∀ x, 0 < x → 0 < D a b x (f x)
  eq : ∀ x, 0 < x → HasDerivAt f ((1-a.q)*E a b x (f x)/(x*D a b x (f x))) x

/-- A nearby constant level bars any visit from above to below. -/
theorem Arc.wall {a : Positive.Profile} {b : ℝ} {f : ℝ → ℝ} (h : Arc a b f) :
    Wall a b := by
  refine ⟨h.bot.le,h.top.le,?_⟩
  by_contra! H
  have hJ : 0 < J a := by
    have := a.q_pos
    unfold J
    positivity
  have hp := mul_pos a.A_pos hJ
  have h₁ : a.A * J a * 1 < b*a.ρ*a.S := by
    simp only [mul_one,J,mul_comm a.A]
    exact H.1
  have h₂ : 2*(1-a.A)*1 < b*(a.S-a.ρ) := by simpa using H.2
  have h₃ : (1-b)*1 < b := by linarith only [h.bot]
  have hb : ∀ᶠ z : ℝ in 𝓝[>] (1:ℝ), 1 < z ∧
      a.A*J a*z < b*a.ρ*a.S ∧ 2*(1-a.A)*z < b*(a.S-a.ρ) ∧ (1-b)*z < b := by
    have hh (u v : ℝ) (he : u*1 < v) : ∀ᶠ z : ℝ in 𝓝[>] (1:ℝ), u*z < v :=
      ((continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const he).filter_mono
        nhdsWithin_le_nhds
    exact (eventually_mem_nhdsWithin.and ((hh _ _ h₁).and ((hh _ _ h₂).and (hh _ _ h₃))))
  obtain ⟨z,hz,ha,hc,hd⟩ := hb.exists
  have ht : z < b*a.ρ*a.S/(a.A*J a) := (lt_div_iff₀ hp).mpr (by linarith only [ha])
  obtain ⟨s,hs,hs'⟩ := (eventually_mem_nhdsWithin.and (h.left.eventually (eventually_gt_nhds ht))).exists
  change 0 < s at hs
  obtain ⟨u,hu,hu'⟩ := ((eventually_gt_atTop s).and (h.right.eventually (eventually_lt_nhds hz))).exists
  have he (x : ℝ) (hx : x ∈ Icc s u) := (h.eq x (hs.trans_le hx.1)).sub_const z
  have hinc := Excursion.upcross hu (fun x hx => (he x hx).differentiableAt) (by
    intro x hx heq
    rw [(he x hx).deriv]
    have hh := hs.trans_le hx.1
    have hE : 0 < E a b x (f x) := by
      rw [sub_eq_zero.mp heq]
      unfold E
      have h₄ := mul_pos (mul_pos (sub_pos.mpr hz) (sub_pos.mpr hd)) (sq_pos_of_pos hh)
      have h₅ := mul_pos (sub_pos.mpr hc) hh
      linarith only [ha,h₄,h₅]
    exact div_pos (mul_pos (sub_pos.mpr a.q_lt) hE) (mul_pos hh (h.positive _ hh)))
    (sub_nonneg.mpr hs'.le)
  exact hu'.not_ge (sub_pos.mp hinc).le

theorem neutral_opposite {p : Params} {a : Positive.Profile} {b : ℝ} {f : ℝ → ℝ}
    (ha : Positive.Represents p a) (hd : 0 < a.d)
    (hc : 0 ≤ 1+4*p.k*p.C) {Γ : Orbit} (hu : Γ ⊆ upperHalfPlane)
    {P : ℝ → ℝ} {r : ℝ} (hr : ReturnAt p.field Γ P r) (hn : deriv P r = 1)
    (hw : Arc a b f) :
    ∃ L : Loop p.field, range L.z = Γ ∧
      0 < ∫ s in 0..L.T, weight L s * desired p (L.z s) :=
  neutral_orbit ha hd hc hu hr hn hw.wall

/-- Original physical abscissa is minus this function of the
positive opposite ordinate and the measured scaled offset. -/
def xx (p : Params) (b z f : ℝ) :=
  (p.q+(1-b)*f)/(p.k*c p)*z+(1-p.A)/c p-p.A/(c p*(1+p.q)*z)

def dx (p : Params) (b z f : ℝ) :=
  (p.q+(1-b)*f)/(p.k*c p)+p.A/(c p*(1+p.q)*z^2)

theorem velocity {p : Params} {a : Positive.Profile} {b z f : ℝ}
    (h : Positive.Represents p a) (hb : p.k*c p^2*a.u = b*(1-b))
    (hz : 0 < z) :
    let V := p.field.eval (-xx p b z f,-z)
    V.2 = D a b z f/(p.k*c p) ∧
    V.1 - dx p b z f*V.2 = (1-b)/(p.k*c p^2)*E a b z f := by
  have hq := h.q ▸ a.q_pos
  have hk := sub_pos.mpr (h.q ▸ a.q_lt)
  have hc : 0 < c p := by unfold c; positivity
  obtain ⟨hj,he⟩ := coeff h
  have hu : a.u = -p.θ := by
    have h₁ := h.correction_eq 0
    have h₂ := h.correction_eq 1
    have h₃ := h.correction_eq (-1)
    unfold Positive.correction at h₁ h₂ h₃
    linarith only [h₁,h₂,h₃]
  have hC : p.C = -p.q*(1+p.q)/((1-p.q)*c p^2) - a.u := by
    change a.u = -(p.C + p.q*(1+p.q)/((1-p.q)*c p^2)) at hu
    rw [hu]
    ring
  have hj' : p.j = (1+p.q)*((1-p.A)^2+p.A/(1-p.q))/c p^2+a.u*a.ρ*a.S := by
    field_simp at hj ⊢
    linarith only [hj]
  have he' : p.e = (1+p.q)*(1-2*p.q)*(1-p.A)/((1-p.q)*c p^2)+a.u*(a.ρ-a.S) := by
    field_simp at he ⊢
    linarith only [he]
  have hu' : a.u = b*(1-b)/((1-p.q)*c p^2) :=
    (eq_div_iff (by positivity)).mpr (by rw [mul_comm,← Params.k,hb])
  dsimp only
  rw [Params.field_eval]
  dsimp only [xx,dx,D,E,J,Params.k,Prod.snd,Prod.fst]
  rw [h.A,h.q,hC,he',hj',hu']
  unfold c
  constructor <;> field_simp <;> ring

/-- The equation of a smooth opposite graph in the physical coordinate.
The separatrix expansions in the manuscript give the endpoint regularity. -/
structure Graph (p : Params) (b : ℝ) (f : ℝ → ℝ) : Prop where
  bot : 1/2 < b
  top : b < 1
  smooth : ContinuousAt f 0
  grad : ContinuousAt (deriv f) 0
  diff : ∀ z, 0 < z → DifferentiableAt ℝ f z
  right : Tendsto f atTop (𝓝 1)
  positive : ∀ z, 0 < z → 0 < (p.field.eval (-xx p b z (f z),-z)).2
  tangent : ∀ z, 0 < z →
    let V := p.field.eval (-xx p b z (f z),-z)
    HasDerivAt (fun x => xx p b x (f x)) (V.1/V.2) z

theorem Graph.arc {p : Params} {a : Positive.Profile} {b : ℝ} {f : ℝ → ℝ}
    (h : Graph p b f) (ha : Positive.Represents p a) (hb : p.k*c p^2*a.u=b*(1-b)) :
    Arc a b f := by
  have hq := ha.q ▸ a.q_pos
  have hk : 0 < p.k := sub_pos.mpr (ha.q ▸ a.q_lt)
  have hc : 0 < c p := by unfold c; positivity
  have ht := sub_pos.mpr h.top
  have hD (z : ℝ) (hz : 0 < z) : 0 < D a b z (f z) := by
    have hv := h.positive z hz
    rw [(velocity ha hb hz).1] at hv
    exact (div_pos_iff_of_pos_right (mul_pos hk hc)).mp hv
  have hE (z : ℝ) (hz : 0 < z) : (z*D a b z (f z))*deriv f z = p.k*E a b z (f z) := by
    let V := p.field.eval (-xx p b z (f z),-z)
    have hv : 0 < V.2 := h.positive z hz
    have h₁ : HasDerivAt (fun t => xx p b t (f t))
        (dx p b z (f z)+(1-b)/(p.k*c p)*z*deriv f z) z := by
      have h₂ := ((((h.diff z hz).hasDerivAt.const_mul (1-b)).const_add p.q).div_const
        (p.k*c p)).mul (hasDerivAt_id' z)
      have h₃ := (hasDerivAt_const z p.A).div
        ((hasDerivAt_id' z).const_mul (c p*(1+p.q))) (by positivity)
      convert! (h₂.add_const ((1-p.A)/c p)).sub h₃ using 1
      unfold dx
      field_simp
      ring
    have hs := (eq_div_iff hv.ne').mp (h₁.unique (h.tangent z hz))
    obtain ⟨hQ,hP⟩ := velocity (f := f z) ha hb hz
    have he : ((1-b)/(p.k*c p)*z*deriv f z)*V.2 = (1-b)/(p.k*c p^2)*E a b z (f z) := by
      change V.1 - dx p b z (f z)*V.2 = _ at hP
      change (_ + _) * V.2 = V.1 at hs
      linarith only [hs,hP]
    unfold V at he
    rw [hQ] at he
    field_simp at he
    linarith only [he]
  have h₀ : E a b 0 (f 0) = 0 := by
    have hleft : ContinuousAt (fun z => (z*D a b z (f z))*deriv f z) 0 := by
      have h₁ := h.smooth
      have h₂ := h.grad
      unfold D
      fun_prop
    have hright : ContinuousAt (fun z => p.k*E a b z (f z)) 0 := by
      have h₁ := h.smooth
      unfold E
      fun_prop
    have hh : (fun z => (z*D a b z (f z))*deriv f z) =ᶠ[𝓝[>] 0]
        (fun z => p.k*E a b z (f z)) := eventually_mem_nhdsWithin.mono hE
    have he := tendsto_nhds_unique ((hleft.tendsto.mono_left nhdsWithin_le_nhds).congr' hh)
      (hright.tendsto.mono_left nhdsWithin_le_nhds)
    simpa [hk.ne'] using he.symm
  have hh : 0 < a.A*J a := by
    have := a.q_pos
    have := a.A_pos
    unfold J
    positivity
  have hf : f 0 = b*a.ρ*a.S/(a.A*J a) := by
    apply (eq_div_iff hh.ne').mpr
    unfold E at h₀
    linarith only [h₀]
  refine ⟨h.bot,h.top,hf ▸ h.smooth.tendsto.mono_left nhdsWithin_le_nhds,h.right,hD,?_⟩
  intro z hz
  have ht' := hE z hz
  rw [Params.k, ←ha.q] at ht'
  have hs : deriv f z = (1-a.q)*E a b z (f z)/(z*D a b z (f z)) :=
    (eq_div_iff (mul_pos hz (hD z hz)).ne').mpr (by rw [mul_comm, ht'])
  rw [←hs]
  exact (h.diff z hz).hasDerivAt

/-- Physical one-orbit application. Only the geometric endpoint
and graph facts for the opposite separatrix remain as hypotheses. -/
theorem neutral_graph {p : Params} {a : Positive.Profile} {b : ℝ} {f : ℝ → ℝ}
    (ha : Positive.Represents p a) (hd : 0 < a.d) (hb : p.k*c p^2*a.u=b*(1-b))
    {Γ : Orbit} (hu : Γ ⊆ upperHalfPlane)
    {P : ℝ → ℝ} {r : ℝ} (hr : ReturnAt p.field Γ P r) (hn : deriv P r = 1)
    (hw : Graph p b f) :
    ∃ L : Loop p.field, range L.z = Γ ∧
      0 < ∫ s in 0..L.T, weight L s * desired p (L.z s) := by
  have hq := ha.q ▸ a.q_pos
  have hk : 0 < p.k := sub_pos.mpr (ha.q ▸ a.q_lt)
  have hc : 0 < c p := by unfold c; positivity
  have he : a.u = -p.θ := by
    have h₁ := ha.correction_eq 0
    have h₂ := ha.correction_eq 1
    have h₃ := ha.correction_eq (-1)
    unfold Positive.correction at h₁ h₂ h₃
    linarith only [h₁,h₂,h₃]
  have hC : 1+4*p.k*p.C = (1-2*b)^2/c p^2 := by
    have hh := hb
    rw [he] at hh
    unfold Params.θ c at hh
    unfold c
    field_simp at hh ⊢
    linarith only [hh]
  exact neutral_opposite ha hd (by rw [hC]; positivity) hu hr hn (hw.arc ha hb)

end
end ChamberMixed
