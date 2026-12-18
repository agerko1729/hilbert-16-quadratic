import PivotThree261
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! On either side of an invariant separator the quadratic field
has an energy with power weight. The linear dissipation coefficient
cannot change sign on both sides unless it vanishes identically. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Dissipation

def body (a b c : ℝ) (p : Plane) := p.1^2 + a + b*p.2 + c*p.2^2
def energy (m a b c : ℝ) (p : Plane) := (p.2^2)^m * body a b c p

theorem continuous_energy {m : ℝ} (hm : 0 < m) (a b c : ℝ) :
    Continuous (energy m a b c) := by
  have hc : Continuous (fun p : Plane => (p.2^2)^m) :=
    (Real.continuous_rpow_const hm.le).comp (continuous_snd.pow 2)
  exact hc.mul (show Continuous (body a b c) by unfold body; fun_prop)

theorem axis {m : ℝ} (hm : 0 < m) {a b c : ℝ} {p : Plane} (he : p.2 = 0) :
    energy m a b c p = 0 := by simp [energy,he,Real.zero_rpow hm.ne']

private theorem weight {y : ℝ → ℝ} {k t m : ℝ} (hy : HasDerivAt y (k*y t) t) (hn : y t ≠ 0) :
    HasDerivAt (fun s => (y s^2)^m) ((y t^2)^m * (2*m*k)) t := by
  have h : HasDerivAt (fun s => y s^2) (2*k*(y t)^2) t :=
    (hy.pow 2).congr_deriv (by simp; ring)
  apply ((Real.hasDerivAt_rpow_const (p:=m) (.inl (pow_ne_zero _ hn))).comp t h).congr_deriv
  rw [Real.rpow_sub_one (pow_ne_zero _ hn)]
  field_simp

structure Form (g : Coeff) : Prop where
  law : ∀ q : Plane, (vel g q).2 = g 10*q.1*q.2
  sign : g 3*g 10 < 0

structure Weights (g : Coeff) (m a b c : ℝ) : Prop where
  pos : 0 < m
  x : g 3+m*g 10 = 0
  zero : g 0 + m*g 10*a = 0
  y : 2*g 2+(2*m+1)*g 10*b = 0
  y2 : g 5+(m+1)*g 10*c = 0

theorem Form.weights {g : Coeff} (h : Form g) : ∃ m a b c, Weights g m a b c := by
  have he := right_ne_zero_of_mul h.sign.ne
  let m := -g 3/g 10
  have hm : 0 < m := div_pos_iff.mpr (mul_pos_iff.mp (by linarith only [h.sign]))
  refine ⟨m,-g 0/(m*g 10),-2*g 2/((2*m+1)*g 10),-g 5/((m+1)*g 10),hm,?_,?_,?_,?_⟩
  · unfold m; field_simp; ring
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring

theorem Weights.rate {g : Coeff} {m a b c : ℝ} (h : Weights g m a b c) (hf : Form g)
    {x : ℝ → Plane} {t k : ℝ} (hx : HasDerivAt x (k • vel g (x t)) t) (hn : (x t).2 ≠ 0) :
    HasDerivAt (energy m a b c ∘ x)
      (2*k*((x t).2^2)^m*(x t).1^2*(g 1+g 4*(x t).2)) t := by
  have h₁ : HasDerivAt (fun s => (x s).1) (k*(vel g (x t)).1) t := by
    simpa using hx.hasFDerivAt.fst.hasDerivAt
  have h₂ : HasDerivAt (fun s => (x s).2) ((k*g 10*(x t).1)*(x t).2) t := by
    simpa [hf.law,mul_assoc] using hx.hasFDerivAt.snd.hasDerivAt
  have hu := weight (m:=m) h₂ hn
  have hv := ((((h₁.pow 2).add_const a).add (h₂.const_mul b)).add ((h₂.pow 2).const_mul c))
  apply (hu.mul hv).congr_deriv
  simp only [Pi.add_apply,Pi.pow_apply,Nat.reduceSub,Nat.cast_ofNat,vel,hom]
  linear_combination 2*k*((x t).2^2)^m*(x t).1^3*h.x +
    2*k*((x t).2^2)^m*(x t).1*h.zero + k*((x t).2^2)^m*(x t).1*(x t).2*h.y +
    2*k*((x t).2^2)^m*(x t).1*(x t).2^2*h.y2

private theorem flat {u : ℝ → ℝ} (hd : Differentiable ℝ u) (hh : ∀ t, 0 ≤ deriv u t)
    (h₁ : Tendsto u atBot (𝓝 0)) (h₂ : Tendsto u atTop (𝓝 0)) : u = fun _ => 0 := by
  have hm := monotone_of_deriv_nonneg hd hh
  funext t
  exact le_antisymm (ge_of_tendsto h₂ ((eventually_ge_atTop t).mono fun _ h => hm h))
    (le_of_tendsto h₁ ((eventually_le_atBot t).mono fun _ h => hm h))

theorem unidirectional {f g : Coeff} {N : Network f} {G : Space → Plane} (C : N.Chart g G)
    (h : Form g) {i j : Space} {z : ℝ → Space} (e : N.Track i j z)
    (hi : (G i).2 = 0) (hj : (G j).2 = 0) (hn : ∀ t, (G (z t)).2 ≠ 0)
    {l : ℝ} (hs : ∀ t, 0 < l*(g 1+g 4*(G (z t)).2)) : False := by
  obtain ⟨m,a,b,c,hW⟩ := h.weights
  let u := fun t => l*energy m a b c (G (z t))
  let B := fun t => 2*(z t).2*((G (z t)).2^2)^m*(l*(g 1+g 4*(G (z t)).2))
  have hp (t : ℝ) : 0 < B t := mul_pos (mul_pos (mul_pos (by norm_num)
    (C.pos _ (N.track_mem e t))) (Real.rpow_pos_of_pos (sq_pos_of_ne_zero (hn t)) _)) (hs t)
  have hd (t : ℝ) : HasDerivAt u (B t * (G (z t)).1^2) t :=
    ((hW.rate h (C.ode _ _ _ e t) (hn t)).const_mul l).congr_deriv (by simp only [B,Function.comp_apply]; ring)
  have he {q : Space} (hq : q ∈ N.knots) (hy : (G q).2 = 0)
      {v : Filter ℝ} (hz : Tendsto z v (𝓝 q)) : Tendsto u v (𝓝 0) := by
    have ht := (((continuous_energy hW.pos a b c).continuousAt.tendsto.comp
      ((C.cont _ (N.knot_mem hq)).tendsto.comp hz)).const_mul l)
    rw [axis hW.pos hy,mul_zero] at ht
    exact ht
  have ht := flat (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv.symm ▸ mul_nonneg (hp t).le (sq_nonneg _))
    (he e.left hi e.start) (he e.right hj e.stop)
  have hx (t : ℝ) : (G (z t)).1 = 0 := by
    have hd' := (hd t).deriv
    rw [ht,deriv_const] at hd'
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hd'.symm).resolve_left (hp t).ne')
  have hrate := (C.X e 0).deriv
  rw [show (fun t => (G (z t)).1) = fun _ => (0:ℝ) from funext hx,deriv_const] at hrate
  apply C.move _ _ _ e 0
  apply Prod.ext ((mul_eq_zero.mp hrate.symm).resolve_left (C.pos _ (N.track_mem e 0)).ne')
  simp [h.law,hx]

end Chambers.Dissipation