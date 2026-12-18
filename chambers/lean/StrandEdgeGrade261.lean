import StrandEdgeChange261

/-! Explicit cost per height on each rail. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Fade
open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
open ChamberWeakWall (Wall)
variable {p:Params} {z:Space}
namespace Edge
variable {d u r l N B T Y q C A:ℝ}
open Wire
variable {m:Plane} {j b t:ℝ}
namespace Stock
variable (h:Stock (decode v) B d u r N T Y) (hw:Well (decode v)) (hc:Crest v m)
include h hw hc
theorem upper (s:Rail v m j b) (ht:t≤0) (hy:(decode v).A≤s.y t):
    grad s t≤16*M N d*B*T*(1-2*d)*(s.y t)^(-2*d):=by
  have hp:=h.ap.trans_le hy
  have hb:=h.factor
  have hm:=zero_lt_one.trans h.rules.heavy
  have hv:=h.Tp
  have hh:(decode v).h (s.y t)/s.y t≤1:=by
    rw [Params.h,div_le_one hp,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right h.big.le hp.le,h.ap]
  have hi:0≤ -2*j*speed (decode v) (s.z t):=by linarith only [descends s ht]
  have he: -2*j*speed (decode v) (s.z t)≤16*M N d*B*T*(1-2*d):=by
    have hd:4≤16*(1-2*d):=by linarith only [h.index.1,h.qu]
    linarith only [h.bound hw hc s ht hy,mul_le_mul_of_nonneg_right hd (show 0≤M N d*B*T by positivity)]
  have hr:(s.y t)^(-2*(decode v).q)≤(s.y t)^(-2*d):=
    Real.rpow_le_rpow_of_exponent_le (h.big.le.trans hy) (by linarith only [h.index.1])
  exact (mul_le_of_le_one_right (by positivity) hh).trans (mul_le_mul he hr (by positivity) (hi.trans he))

omit h hw hc in
theorem lower (s:Rail v m j b) (ht:t≤0) (hy:s.y t≤(decode v).A):grad s t≤0:=by
  have hp:=s.pos.trans_le (above s ht)
  have hi:0≤ -2*j*speed (decode v) (s.z t):=by linarith only [descends s ht]
  have hh:(decode v).h (s.y t)≤0:=div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) (by positivity)) hp.le
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (div_nonpos_of_nonpos_of_nonneg hh hp.le)

theorem cost (s:Rail v m (-1) b) (ht:t≤0) (hy:Y≤s.y t) (hu:s.y t≤2*Y):
    B*bounty r d T Y/Y≤ -grad s t:=by
  have hY:=h.rules.low
  have hz:=hY.trans_le hy
  have hb:=h.factor
  have hK:=Kpos (r:=r) h.Tp hY
  have hf:=h.fast hw hc s ht hy hu
  have hx:0≤speed (decode v) (s.z t):=le_trans (by positivity) hf
  have hv:(2*Y)^(-2*d)≤(s.y t)^(-2*(decode v).q):=
    (Real.rpow_le_rpow_of_nonpos hz hu (show -2*d≤0 by linarith only [h.rules.pos])).trans
    (Real.rpow_le_rpow_of_exponent_ge hz (by linarith only [hu,h.rules.small]) (by linarith only [h.index.1]))
  have hi:1/(8*Y^2)≤ -((decode v).h (s.y t)/s.y t):=by
    have hk:1/2≤(decode v).A-s.y t:=by linarith only [h.big,h.rules.small,hu]
    have hl:=le_mul_of_one_le_right (show 0≤(decode v).A-s.y t by linarith only [hk]) (le_add_of_nonneg_right hz.le)
    rw [Params.h,div_div,←neg_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (hk.trans hl) (show 0≤8*Y^2 by positivity),
      pow_le_pow_left₀ hz.le hu 2]
  calc
    _ = (B*K r T Y)*(2*Y)^(-2*d)*(1/(8*Y^2)):=by unfold bounty;ring
    _ ≤ (2*speed (decode v) (s.z t))*(s.y t)^(-2*(decode v).q)*(-((decode v).h (s.y t)/s.y t)):=by
      exact mul_le_mul (mul_le_mul (by linarith only [hf]) hv (by positivity) (by positivity)) hi (by positivity) (by positivity)
    _ = _:=by unfold grad;ring
end Stock
end Edge
end Chambers.Sct.Jump.Fade
