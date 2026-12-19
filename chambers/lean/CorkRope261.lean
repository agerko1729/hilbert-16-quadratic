import CorkHeight261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Basin.Load
open FourCycles FourCycles.Saddle
variable {v:Params} {l n:ℝ}
def loss (l:ℝ):=1/(1+l)^2-1/2
theorem trade (hl:0<l):cap l*loss l<1/3:=by
  unfold cap loss
  field_simp
  nlinarith only [hl,sq_nonneg (10*l-1),pow_pos hl 3]
theorem bridge (h:Load v) (hl:0<l) (hu:l≤1/2) (hn:v.A<n) (he:Saddle.F v l=Saddle.F v n):
    ratio l n*n≤v.A ∧ ratio l n*n<(4+v.A)/3:=by
  have hp:=h.mode.1.trans hn
  have hq:0<ratio l n:=Real.rpow_pos_of_pos (div_pos hl hp) _
  have hf:=h.cap₀ hl hu hn he
  have hr:=root hl hp
  have hs:(ratio l n*n)^2≤cap l*v.A:=by
    apply le_of_mul_le_mul_left _ hq
    linarith only [hf,hr]
  have hc:cap l<16/9:=by unfold cap;linarith only [hu]
  have hh:=mul_lt_mul_of_pos_right hc h.mode.1
  constructor
  · nlinarith only [h.size,hs,hh]
  have hz:(ratio l n*n)^2<((4+v.A)/3)^2:=by nlinarith only [hs,hh,sq_nonneg (v.A-4)]
  exact (sq_lt_sq₀ (mul_pos hq hp).le (by linarith only [h.size])).mp hz
theorem estimate (h:Load v) (hl:0<l) (hu:l≤1/2) (hn:v.A<n) (he:Saddle.F v l=Saddle.F v n)
    (hw:W v n=W v l):v.β*v.A/3<v.θ*n:=by
  have hp:=h.mode.1.trans hn
  have hv:l<v.A:=by linarith only [hu,h.size]
  have ha:=h.mode.1
  have hq:=h.mode.2.2.1
  have hk:=h.hk
  have hn' :=S_pos v hp
  have hl' :=S_pos v hl
  have ht:=h.theta
  have hb:=h.beta
  have hx:S v l≤ratio l n*S v n:=by
    rw [←div_le_iff₀ hn']
    unfold S ratio
    rw [←Real.div_rpow hl.le hp.le]
    exact Real.rpow_le_rpow_of_exponent_ge (div_pos hl hp) ((div_le_one hp).mpr (hv.trans hn).le)
      (by unfold Params.k;linarith only [h.low])
  have hy:v.β/2≤v.α/(v.A-l):=(le_div_iff₀ (sub_pos.mpr hv)).mpr
    (by linarith only [h.full,mul_pos hb hl])
  have h₁:v.β/(1+l)≤v.β:=div_le_self hb.le (by linarith only [hl])
  have hh:S v n*(v.β/(1+n)+v.α/(n-v.A)-v.θ)=
      S v l*(v.β/(1+l)-v.α/(v.A-l)-v.θ):=by
    rw [force_regular v ha hk.ne' hq.ne' (by positivity) (by positivity) hp hn.ne',
        force_regular v ha hk.ne' hq.ne' (by positivity) (by positivity) hl hv.ne,he] at hw
    rw [show v.A-l= -(l-v.A) by ring,div_neg]
    unfold J pole at hw
    linear_combination hw
  have h₂:v.β/(1+n)+v.α/(n-v.A)-v.θ≤ratio l n*(v.β/2):=by
    apply le_of_mul_le_mul_left _ hn'
    rw [hh]
    linarith only [mul_le_mul_of_nonneg_right hx (half_pos hb).le,
      mul_le_mul_of_nonneg_left (show v.β/(1+l)-v.α/(v.A-l)-v.θ≤v.β/2 by linarith only [hy,h₁,ht]) hl'.le]
  have h₃:2*v.β/3≤v.β/(1+n)*n:=by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [mul_nonneg hb.le (sub_nonneg.mpr (h.size.trans hn.le))]
  have h₄:v.α≤v.α/(n-v.A)*n:=by
    rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hn)]
    linarith only [mul_pos h.alpha ha]
  linarith only [h.full,h₃,h₄,mul_le_mul_of_nonneg_right h₂ hp.le,
    mul_lt_mul_of_pos_right (h.bridge hl hu hn he).2 hb]
end Basin.Load
end Chambers.Sct.Inlet
