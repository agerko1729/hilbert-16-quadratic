import SctCutLarge261

/-! Parameterizing the simultaneous wall by its
    angular slope and its affine slope. In the
    large-slope region the trace can reach zero
    with the angular slope fixed. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Cut
variable {P : Base} {r z : ℝ}

theorem Large.negative (h : Large P r) : P.first<0 ∧ P.d<P.h := by
  have hb : 0<P.b := by rw [h.b];exact mul_pos h.a (pow_pos h.pos 2)
  have he : r*P.h=2*P.b := by rw [h.h,h.b];ring
  have hs : P.d<P.h := (mul_lt_mul_iff_right₀ h.pos).mp (by linarith only [he,h.off,hb])
  refine ⟨neg_of_mul_neg_right ?_ h.pos.le,hs⟩
  unfold Base.first SecWeak.ell
  linarith only [mul_le_mul_of_nonneg_left h.off (show 0≤P.a+3*P.b by linarith only [hb,h.a]),
    congrArg ((P.a+2*P.b-1)*·) he, mul_pos (add_pos hb zero_lt_one) (add_pos h.a hb)]

def den (z r : ℝ) := (1+r*z)^2-(z-r)^2
def num (z r : ℝ) := r^2*z^3+3*r*z^2+r-z^3
def patch (z r : ℝ) : Base :=
  let a := (1+z^2)^2/den z r
  (((a,a*r^2),(2*a*r,2*num z r/den z r)),z)

theorem patch_value (he : den z r≠0) :
    (patch z r).cubic z=0 ∧ (patch z r).k=(patch z r).w ∧
    ((patch z r).b-(patch z r).d*r-1)*den z r=(1+r*z)^2*(z^2-2*r*z-1) := by
  simp only [patch,Base.cubic,Base.k,Base.w,Base.a,Base.b,Base.h,Base.d,Base.z]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> unfold den num <;> ring

theorem patch_eq (ha : 0<P.a) (hb : P.b=P.a*r^2) (hh : P.h=2*P.a*r)
    (hc : P.cubic P.z=0) (hw : P.k=P.w) : 0<den P.z r ∧ patch P.z r=P := by
  have h₁ : P.a*(1-r^2)+2*P.d*P.z=1+3*P.z^2 := by
    unfold Base.k Base.w at hw;rw [hb] at hw
    linarith only [hw]
  have h₂ : 2*P.a*r-P.d*(1-P.z^2)=2*P.z^3 := by
    unfold Base.cubic at hc;rw [hh,hb] at hc
    linear_combination hc+P.z*h₁
  have he : P.a*den P.z r=(1+P.z^2)^2 := by
    unfold den
    linear_combination (1-P.z^2)*h₁+2*P.z*h₂
  have hd : P.d*den P.z r=2*num P.z r := by
    unfold den num
    linear_combination 2*r*h₁-(1-r^2)*h₂
  have ht : 0<den P.z r := pos_of_mul_pos_right (he.symm ▸ (by positivity : 0<(1+P.z^2)^2)) ha.le
  refine ⟨ht,?_⟩
  rw [patch,←he,←hd,mul_div_cancel_right₀ _ ht.ne',mul_div_cancel_right₀ _ ht.ne',←hb,←hh]
  rfl

theorem num_inc (hz : 0<z) : MonotoneOn (num z) (Ici 0) := by
  intro a ha b hb hab;unfold num
  gcongr

theorem den_pos (hz : 1<z) (hr : (z-1)/(z+1)<r) : 0<den z r := by
  have hp : 0<r := (div_pos (by linarith only [hz]) (by linarith only [hz])).trans hr
  have hm := (div_lt_iff₀ (by linarith only [hz] : 0<z+1)).mp hr
  have he : 0<1+r*z+z-r := by linarith only [hz,mul_pos hp (sub_pos.mpr hz)]
  unfold den;linarith only [mul_pos he (show 0<1+r*z-z+r by linarith only [hm])]

theorem num_start (hz : 1<z) : num z ((z-1)/(z+1))<0 := by
  have hn : 0<z+1 := by linarith only [hz]
  rw [show num z ((z-1)/(z+1))= -(1+z^2)^2/(z+1)^2 by unfold num;field_simp;ring]
  exact div_neg_of_neg_of_pos (by apply neg_neg_of_pos;positivity) (pow_pos hn 2)

theorem next (hr : 0<r) (hz : 0<z) (hv : 0<den z r) (h : Large (patch z r) r) :
    ∃ t≤r, (patch z t).d=0 ∧ ∀ u∈Icc t r, 0<den z u ∧ Large (patch z u) u := by
  have hu : 0≤z^2-2*r*z-1 := by
    apply nonneg_of_mul_nonneg_right _ (show 0<(1+r*z)^2 by positivity)
    rw [←(patch_value hv.ne').2.2];exact mul_nonneg (sub_nonneg.mpr h.off) hv.le
  have hz' : 1<z := by nlinarith only [hz,hu,mul_pos hr hz]
  let k := (z-1)/(z+1)
  have hk : 0<k := div_pos (sub_pos.mpr hz') (by positivity)
  have hkr : k<r := by
    apply (div_lt_iff₀ (by positivity)).mpr
    by_contra! hn
    have he : 0<1+r*z+z-r := by linarith only [hz,mul_pos hr (sub_pos.mpr hz')]
    unfold den at hv
    linarith only [hv,mul_nonpos_of_nonneg_of_nonpos he.le (show 1+r*z-z+r≤0 by linarith only [hn])]
  have h₀ : num z k<0 := num_start hz'
  have h₁ : 0≤num z r := by
    have he : 0≤2*num z r/den z r := h.d
    linarith only [(le_div_iff₀ hv).mp he]
  have hc : Continuous (num z) := by unfold num;fun_prop
  obtain ⟨t,ht,he⟩:=intermediate_value_Icc hkr.le hc.continuousOn ⟨h₀.le,h₁⟩
  have hkt : k<t := ht.1.lt_of_ne (fun e=>h₀.ne (e.symm ▸ he))
  refine ⟨t,ht.2,by simp [patch,Base.d,he],fun x hx=>?_⟩
  have hkx := hkt.trans_le hx.1
  have hpx:=hk.trans hkx
  have hdx:=den_pos hz' hkx
  have hn:=(num_inc hz) (hk.trans hkt).le hpx.le hx.1
  rw [he] at hn
  refine ⟨hdx,div_pos (by positivity) hdx,rfl,rfl,div_nonneg (by positivity) hdx.le,hpx,?_⟩
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ hdx
  rw [(patch_value hdx.ne').2.2]
  exact mul_nonneg (sq_nonneg _) (by linarith only [hu,mul_le_mul_of_nonneg_right hx.2 hz.le])

theorem patch_cont (h : den z r≠0) : ContinuousAt (patch z) r := by
  unfold patch num den at *;fun_prop (disch:=assumption)
end Chambers.Sct.Cut