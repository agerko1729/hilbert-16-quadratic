import BautinLow261
import PoleConnection261

/-! The hyperbola chart of leading degree two. A positive
ordinate zero is necessarily the pivot. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin
open FourCycles (Params)

theorem high (p : Params) (h : leadingTag (model p)=2) : 0<p.q ∧ p.C<0 := by
  simp [leadingTag,Binary.leadingClass,Binary.resultant,Binary.orient,model] at h
  split_ifs at h with hp hr
  all_goals try omega
  rcases mul_neg_iff.mp hp with hh|hh
  · exact hh
  linarith

namespace Sky
variable {q c : ℝ}

def coeff (q v : ℝ) := q-3+(1-3*q)*v
def cubic (q v z : ℝ) := coeff q v*z^3+3*(2-q)*(1-v)*z^2-3*(1-q)*z-q

theorem cubic_negative {v z : ℝ} (h : 0<q) (hk : q<1) (hv : 0<v)
    (hc : coeff q v<0) (hz : 0<z) : cubic q v z<0 := by
  have hd : 0<1-q := sub_pos.mpr hk
  have he : 0<2-q := by linarith
  rcases le_total 1 v with hu|hu
  · unfold cubic
    have hh := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (show 0≤3*(2-q) by positivity) (sub_nonpos.mpr hu)) (sq_nonneg z)
    linarith only [mul_neg_of_neg_of_pos hc (pow_pos hz 3),hh,mul_pos hd hz,h]
  have hh : cubic q v z=(1-v)*(((q-3)*z-q)*(z-1)^2)+v*(-(2+2*q)*z^3-3*(1-q)*z-q) := by
    unfold cubic coeff;ring
  rw [hh]
  have ha : (q-3)*z-q<0 := by nlinarith
  have hb : -(2+2*q)*z^3-3*(1-q)*z-q<0 := by
    have : 0 < (2+2*q)*z^3+3*(1-q)*z+q := by positivity
    linarith
  exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu)
    (mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg _))) (mul_neg_of_pos_of_neg hv hb)

theorem factor (h : Range q c) {z : ℝ} (hz : 0<z) :
    (1+2*q)^2*z^2*(opposite q c).R ((opposite q c).A*z)=
    (z-1)*cubic q (1/(5*c^2)) z := by
  have h₁ := h.lower
  have h₂ : 0<4-2*q := by linarith [h.upper]
  have hc := h.damping
  dsimp [Params.R,Params.xNull,opposite,cubic,coeff]
  generalize he : 1+2*q=x at h₁ ⊢
  generalize hg : 4-2*q=y at h₂ ⊢
  field_simp
  rw [←he,←hg]
  ring

theorem axial (h : Range q c) (h₁ : 0<q) (h₂ : (opposite q c).C<0)
    {v : Plane} (hv : 0≤v.2) (hz : vel (model (opposite q c)) v=0) :
    v=Wheel.Hyperbola.center (opposite q c) := by
  let p := opposite q c
  have hp := h.hp.1
  change 0<p.A at hp
  have hk : 0<1+2*p.q := h.lower
  have hd : 0<p.A/(1+2*p.q) := by positivity
  have he := congrArg Prod.snd hz
  change (vel (model p) v).2=0 at he
  simp [vel,hom,model] at he
  have hy : 0<v.2 := hv.lt_of_ne' (by intro hh;rw [hh] at he;linarith)
  have hx : v.1=p.xNull v.2 := by
    unfold Params.xNull
    field_simp at he ⊢
    linarith only [he]
  have hr : p.R v.2=0 := by
    have hh := congrArg Prod.fst hz
    change (vel (model p) v).1=0 at hh
    simp [vel,hom,model,hx] at hh
    unfold Params.R
    linarith only [hh]
  have hf : coeff q (1/(5*c^2))<0 := by
    have hn : 0<(4-2*q)^2 := sq_pos_of_pos (by linarith [h.upper])
    have hh := ((div_neg_iff.mp h₂).resolve_left (fun he => hn.not_gt he.2)).1
    simpa [coeff,div_eq_mul_inv] using hh
  let z := v.2/p.A
  have hv : 0<z := div_pos hy hp
  have hg := cubic_negative h₁ h.upper (by have := h.damping;positivity) hf hv
  have hh := factor h hv
  rw [show (opposite q c).A*z=v.2 from mul_div_cancel₀ _ hp.ne',hr,mul_zero] at hh
  have hA : v.2=p.A := (div_eq_one_iff_eq hp.ne').mp (sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_right hg.ne))
  refine Prod.ext ?_ hA
  change v.1= -1/(1+2*p.q)
  rw [hx,hA]
  unfold Params.xNull
  field_simp

end Sky
end Chambers.Bautin
