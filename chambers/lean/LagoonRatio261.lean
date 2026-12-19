import LagoonCarry261
import LagoonFiber261

/-! The sign of the active secant bounds the ratios of the
    root spacings, including when the marked determinant shrinks. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet.Site
open Lagoon (Sec)
variable {a:Sheet} {r i:ℝ} (h:a.Site r i)
include h
theorem hw:1<a.w:=h.pos.2.2.trans h.good.sorted.2.1
theorem axis:a.q*((a.arm r).α)^2*(i-1)*(a.w-1)=1-r:=by
  have he:=h.good.pos.ne'
  rw [h.root_prod,mul_ne_zero_iff,mul_ne_zero_iff,mul_ne_zero_iff] at he
  rw [h.ratio];field_simp [he.1.1.1,he.1.2,he.2]
theorem saddle_rate:(a.arm r).d*r=(a.arm r).α*((1+a.q)*(1+r)-a.q*(i+a.w)):=by
  change _/r*r=_
  rw [div_mul_cancel₀ _ h.rates.1.ne']
  change _*((1+2*a.q)*r+a.B)=_
  rw [h.coefs.1];ring
theorem active:(a.arm r).d*a.ω*r=a.atTrace r 0:=by
  have he:(a.arm r).α*a.ω=1-r:=h.live.radii
  unfold atTrace
  rw [add_zero,h.coefs.1]
  linear_combination a.ω*h.saddle_rate+((1+a.q)*(1+r)-a.q*(i+a.w))*he
theorem ratioA:r*(a.arm r).A=(1+a.q*(a.w-1)*(a.arm r).α^2)*(1+a.q*(i-1)*(a.arm r).α^2):=by
  have he:(a.arm r).m*r=1-r:=h.live.scale
  unfold Sec.A Sec.idx
  linear_combination (1+(a.arm r).α^2)*he-(a.arm r).α*h.saddle_rate-a.q*(a.arm r).α^2*h.axis
theorem bracket:a.q*(a.w-1)*(a.arm r).α^2≤max 1 r:=by
  rcases h.side with ⟨rfl,rfl,hh⟩|⟨rfl,rfl,hh⟩
  · rw [max_eq_right h.pos.2.2.le]
    apply le_of_mul_le_mul_right _ (sub_pos.mpr h.pos.2.1)
    have he:=h.axis
    rw [sigma] at hh
    unfold chordRate at hh
    linarith only [hh,he,mul_pos (mul_pos h.good.1.1 (sub_pos.mpr h.pos.2.2)) (sub_pos.mpr h.pos.2.1)]
  rw [max_eq_left h.pos.2.1.le]
  apply le_of_mul_le_mul_right _ (sub_pos.mpr h.pos.2.2)
  have he:=h.axis
  rw [sigma] at hh
  unfold chordRate at hh
  linarith only [hh,he,mul_pos (mul_pos (sub_pos.mpr h.good.1.2) (sub_pos.mpr h.pos.2.2)) (sub_pos.mpr h.pos.2.1)]
theorem upper_r:max 1 r≤1+1/a.q:=by
  have hq:=h.good.1.1
  have he:1≤1+1/a.q:=le_add_of_nonneg_right (one_div_pos.mpr hq).le
  apply max_le he
  rcases h.side with ⟨rfl,rfl,hh⟩|⟨rfl,rfl,_⟩
  · have hv:a.Frame:=⟨h.good.1,h.pos,hh.le⟩
    have hi:a.v-1≤1/a.q:=(le_div_iff₀ hq).mpr (by
      linarith only [hv.bound,h.pos.1,mul_lt_mul_of_pos_left hv.lead (sub_pos.mpr h.pos.2.2)])
    linarith only [hi]
  exact h.pos.2.1.le.trans he
theorem boundA:r*(a.arm r).A≤(2+1/a.q)^2:=by
  rw [h.ratioA]
  let z:=a.q*(a.arm r).α^2
  have hz:0<z:=mul_pos h.good.1.1 (sq_pos_of_ne_zero h.live.na)
  have hj:1+z*(i-1)≤1+z*(a.w-1):=by gcongr;exact h.rates.2.2.2.1.le
  have hk:0≤1+z*(a.w-1):=by linarith only [mul_pos hz (sub_pos.mpr h.hw)]
  have ha:1+z*(a.w-1)≤2+1/a.q:=by unfold z;linarith only [h.bracket.trans h.upper_r]
  calc
    _=(1+z*(a.w-1))*(1+z*(i-1)):=by unfold z;ring
    _≤(1+z*(a.w-1))^2:=by rw [pow_two];exact mul_le_mul_of_nonneg_left hj hk
    _≤_:=pow_le_pow_left₀ hk ha 2
end Sheet.Site
end Chambers.Sct.Inlet
