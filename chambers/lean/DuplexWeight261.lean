import ShiftEndpoint261
import Dulac261

/-! A Dulac multiplier in the vertical invariant-line case. Its
weighted divergence is bounded below by the smaller source trace
times the positive density. -/
open Set Function
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine
variable {a : Pair} {e : ℝ} {p : Plane}

def t₀ (a : Pair) := |a.β|/(2*a.v)
def t₁ (a : Pair) := a.t₀*a.β/a.g
def t₂ (a : Pair) (e : ℝ) := (2*a.c-a.g+a.t₀*(e+a.ρ*a.β))/a.g

def rhoD (a : Pair) (e : ℝ) (p : Plane) :=
  Real.exp (a.t₀*p.2+a.t₁*p.1+a.t₂ e*Real.log (p.1-a.ρ))
def rhoV (a : Pair) (e : ℝ) (p : Plane) := a.rhoD e p • vel (a.form e) p

theorem smoothRho (h : p.1≠a.ρ) : ContDiffAt ℝ 1 (a.rhoV e) p := by
  unfold rhoV rhoD vel hom
  fun_prop (disch := exact sub_ne_zero.mpr h)

theorem derivativeRho (hn : p.1≠a.ρ) (u : Plane) :
    fderiv ℝ (a.rhoV e) p u = a.rhoD e p • act (jac (a.form e) p) u +
      (a.rhoD e p * (a.t₀*u.2+a.t₁*u.1+a.t₂ e*(u.1/(p.1-a.ρ)))) • vel (a.form e) p := by
  let z := Flux.ray p u
  have hp : z 0 = p := by simp [z,Flux.ray]
  have hz : HasDerivAt z u 0 := Flux.ray_deriv _ _ _
  have hv := Binest.vel_rate (a.form e) hz
  have hw : HasDerivAt (a.rhoD e ∘ z)
      (a.rhoD e p * (a.t₀*u.2+a.t₁*u.1+a.t₂ e*(u.1/(p.1-a.ρ)))) 0 := by
    have hzx : HasDerivAt (fun s => (z s).1) u.1 0 := hz.fst
    have hzy : HasDerivAt (fun s => (z s).2) u.2 0 := hz.snd
    have hx := ((hzx.sub_const a.ρ).log (by rw [hp];exact sub_ne_zero.mpr hn)).const_mul (a.t₂ e)
    have he := (((hzy.const_mul a.t₀).add (hzx.const_mul a.t₁)).add hx).exp
    convert! he using 1
    simp only [comp_apply,hp,rhoD,Pi.add_apply]
  have hd := ((smoothRho (e:=e) (hp.symm ▸ hn)).differentiableAt one_ne_zero).hasFDerivAt
  have he := (hd.comp_hasDerivAt 0 hz).unique (hw.smul hv)
  simpa only [comp_apply,hp] using he

theorem divergenceRho (hn : p.1≠a.ρ) (h : a.Good) (hm : a.μ=0) :
    Flux.div (a.rhoV e) p = a.rhoD e p * (e+a.β*p.1+a.t₀*(a.v*(p.1^2-1)+a.c*p.2^2)) := by
  rw [Flux.div,Flux.trace,derivativeRho hn,derivativeRho hn,a.motion]
  have ha := h.1.ne'
  have hb := sub_ne_zero.mpr hn
  simp [jac,act,form,t₁,t₂,hm]
  field_simp; ring

theorem positiveRho (hn : p.1≠a.ρ) (h : a.Good) (hm : a.μ=0) (hc : 0<a.cross) (he : |a.β|<e) :
    0<Flux.div (a.rhoV e) p := by
  rw [divergenceRho hn h hm]
  apply mul_pos (Real.exp_pos _)
  have hv := h.2.1
  have ht : 0≤a.t₀ := by unfold t₀;positivity
  have hd : a.t₀*a.v=|a.β|/2 := by unfold t₀;field_simp
  have hh : 0<a.c := by simpa [Pair.cross,hm] using hc
  have hj := mul_nonneg ht (mul_nonneg hh.le (sq_nonneg p.2))
  rw [mul_add,←mul_assoc,hd]
  rcases le_or_gt 0 a.β with h₁|h₁
  · rw [abs_of_nonneg h₁] at he ⊢
    linarith only [he,hj,mul_nonneg h₁ (sq_nonneg (1+p.1))]
  rw [abs_of_neg h₁] at he ⊢
  linarith only [he,hj,mul_nonpos_of_nonpos_of_nonneg h₁.le (sq_nonneg (1-p.1))]
end Chambers.Twin.Pair