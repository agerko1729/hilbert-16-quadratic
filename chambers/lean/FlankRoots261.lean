import OtherMark261

/-! With three known distinct positive roots, synthetic division gives
a fourth positive root when the two end coefficients have the same sign. -/
open Set FourCycles
noncomputable section
namespace ChamberInputs.Flank
variable {p : DoubleParams} {v : Plane} {a b c m y : ℝ}
theorem real_root (he : p.field.eval v=0) (hy : 0<v.2) : p.R v.2=0 := by
  have hu := congrArg Prod.snd he
  simp [DoubleParams.field,Perko.Chart.field,Field.eval,Poly.eval] at hu
  have hv : Other.point p v.2=v := Prod.ext ((div_eq_iff hy.ne').mpr (by linarith only [hu])) rfl
  change (p.field.eval (Other.point p v.2)).1=0
  rw [hv,he];rfl

def Four (p : DoubleParams) (a b c m : ℝ) :=
  ∀ y:ℝ, Other.quartic p 1 y=p.C*(y-a)*(y-b)*(y-c)*(y-m)

theorem Four.eval (h : Four p a b c m) (hy : y≠0) :
    y^2*p.R y=p.C*(y-a)*(y-b)*(y-c)*(y-m) := by
  have he := h y
  simpa only [Other.eval one_ne_zero hy,div_one,one_pow,one_mul] using he
theorem Four.root (h : Four p a b c m) (hb : 0<b) : p.R b=0 := by
  have he := h.eval hb.ne'
  rw [sub_self,mul_zero,zero_mul,zero_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hb.ne')

private theorem expand {C J K D E : ℝ} (hC : C≠0) (hac : a≠c) (ham : a≠m) (hcm : c≠m)
    (ha : C*a^4+E*a^3+J*a^2+D*a+K=0)
    (hc : C*c^4+E*c^3+J*c^2+D*c+K=0)
    (hm : C*m^4+E*m^3+J*m^2+D*m+K=0) :
    ∃ b:ℝ,∀ y:ℝ,C*y^4+E*y^3+J*y^2+D*y+K=C*(y-a)*(y-b)*(y-c)*(y-m) := by
  let P := fun y => C*y^4+E*y^3+J*y^2+D*y+K
  let Q := fun y => C*(y^3+a*y^2+a^2*y+a^3)+E*(y^2+a*y+a^2)+J*(y+a)+D
  let T := fun y => C*(y^2+(a+c)*y+a^2+a*c+c^2)+E*(y+a+c)+J
  have h₁ (y:ℝ) : P y=(y-a)*Q y := by unfold P Q;linear_combination ha
  have hv : Q c=0 := (mul_eq_zero.mp ((h₁ c).symm.trans hc)).resolve_left (sub_ne_zero.mpr hac.symm)
  have h₂ (y:ℝ) : Q y=(y-c)*T y := by unfold Q T;unfold Q at hv;linear_combination hv
  have hv : Q m=0 := (mul_eq_zero.mp ((h₁ m).symm.trans hm)).resolve_left (sub_ne_zero.mpr ham.symm)
  have ht : T m=0 := (mul_eq_zero.mp ((h₂ m).symm.trans hv)).resolve_left (sub_ne_zero.mpr hcm.symm)
  have h₃ (y:ℝ) : T y=(y-m)*(C*(y+a+c+m)+E) := by unfold T at ht ⊢;linear_combination ht
  refine ⟨-(a+c+m)-E/C,fun y => ?_⟩
  change P y=_
  rw [h₁,h₂,h₃]
  field_simp;ring

theorem four (hp : p.regular) (hl : 0<p.q*p.C) (ha : 0<a) (hc : 0<c) (hm : 0<m)
    (hac : a≠c) (ham : a≠m) (hcm : c≠m) (hr : p.R a=0) (hs : p.R c=0) (ht : p.R m=0) :
    ∃ b:ℝ,0<b ∧ Four p a b c m := by
  let K := p.q*p.chart.g^2
  let D := -(1+p.K)*p.chart.g
  let J := p.chart.g+p.j
  have hv (y:ℝ) : p.C*y^4+p.e*y^3+J*y^2+D*y+K=Other.quartic p 1 y := by
    unfold Other.quartic J D K;ring
  have h₁ {y : ℝ} (hy : 0<y) (he : p.R y=0) : p.C*y^4+p.e*y^3+J*y^2+D*y+K=0 := by
    rw [hv,Other.eval one_ne_zero hy.ne',div_one,he,mul_zero]
  have hh := right_ne_zero_of_mul hl.ne'
  obtain ⟨b,hb⟩ := expand hh hac ham hcm (h₁ ha hr) (h₁ hc hs) (h₁ hm ht)
  refine ⟨b,?_,fun y => (hv y).symm.trans (hb y)⟩
  have hg : p.chart.g≠0 := div_ne_zero (zero_lt_one.trans hp.1).ne' hp.2.2.2.2
  have he : (p.C^2*a*c*m)*b=(p.q*p.C)*p.chart.g^2 := by
    have he := hb 0
    unfold K at he
    linear_combination -p.C*he
  exact pos_of_mul_pos_right (he.symm ▸ mul_pos hl (sq_pos_of_ne_zero hg)) (by positivity)
end ChamberInputs.Flank