import SkiesGustTide261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave.Tide
open Chambers.Affine Trine Wheel
variable {p C s h z u:ℝ} {x y:Box}
def Move (e:Bool) (p:ℝ) (x y:Box) (s h:ℝ):=
  if e then c x≤c y ∧ 0≤shift p x s ∧ shift p y h≤shift p x s
  else c y≤c x ∧ b x+2≤c y ∧ shift p x s≤0 ∧ shift p x s*(c y-1)≤shift p y h*(c x-1)
def dir (e:Bool):ℝ:=if e then 1 else -1
namespace Twin
variable (v:Twin p x y) {e:Bool}
include v
theorem ratio (hz: -1≤z): (c x≤c y→1≤J x y z) ∧(c y≤c x→J x y z≤1):=by
  let j:=J x y z
  have he:=v.sq hz
  constructor
  · intro h
    have hu:1≤j^2:=le_of_mul_le_mul_right (by rw [one_mul,he];exact add_le_add_left h z) (v.cell hz)
    nlinarith only [v.pos hz,hu]
  intro h
  have hu:j^2≤1:=le_of_mul_le_mul_right (by rw [one_mul,he];exact add_le_add_left h z) (v.cell hz)
  nlinarith only [v.pos hz,hu]
theorem ground (hz: -1≤z) (hb:z<b x):
    b x-z+J x y z*(c x+z)≤K p x y z:=by
  rw [v.simple]
  have hp:=v.old.power
  have he:=mul_pos hp (mul_pos (v.pos hz) (v.cell hz))
  unfold k;linarith only [he,hp,mul_pos hp v.old.ap,v.old.outer,hb,mul_lt_mul_of_pos_left hb hp]
theorem brace (hm:Move e p x y s h) (hz: -1≤z) (hb:z<b x) (hu: -(b x-z)*(c x+z)≤u):
    0≤K p x y z+(1+J x y z)*u/(2*J x y z*(c x+z)):=by
  have hp:=v.pos hz
  have hv:=v.cell hz
  have hg:=mul_le_mul_of_nonneg_left (v.ground hz hb) hp.le
  have hs:(1+J x y z)*(b x-z)≤2*J x y z*K p x y z:=by
    cases e
    · have he:b x+2≤c y:=hm.2.1
      linarith only [hg,v.sq hz,he,hz,mul_pos hp (sub_pos.mpr hb),hb]
    have he:1≤J x y z:=(v.ratio hz).1 hm.1
    linarith only [hg,mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hb.le),mul_pos (sq_pos_of_pos hp) hv]
  apply nonneg_of_mul_nonneg_left _ (show 0<2*J x y z*(c x+z) by positivity)
  rw [add_mul,div_mul_cancel₀ _ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hs hv.le,mul_le_mul_of_nonneg_left hu (by positivity:0≤1+J x y z)]
theorem flow (hm:Move e p x y s h) (hz: -1≤z) (hb:z<b x) (hu: -(b x-z)*(c x+z)≤u):
    0≤dir e*compare p x y s h z u:=by
  have hg:=v.brace hm hz hb hu
  have hh:0≤1+z:=by linarith only [hz]
  rw [v.ident hz]
  cases e
  · obtain ⟨he,hb,hs,hc⟩:=hm
    have hv:=v.pos hz
    have hf:0<c x-1:=sub_pos.mpr v.old.side
    have hj: J x y z≤1:=(v.ratio hz).2 he
    have h₁:c y-1≤J x y z*(c x-1):=by
      have ht:J x y z^2≤J x y z:=by linarith only [mul_le_mul_of_nonneg_left hj hv.le]
      linarith only [v.sq hz,mul_le_mul_of_nonneg_right ht (v.cell hz).le,mul_le_mul_of_nonneg_right hj hh]
    have h₂:J x y z*shift p x s≤shift p y h:=le_of_mul_le_mul_right
      (by linarith only [hc,mul_le_mul_of_nonpos_left h₁ hs]) hf
    simp only [dir,Bool.false_eq_true,↓reduceIte,neg_one_mul,neg_nonneg]
    exact add_nonpos (sub_nonpos.mpr h₂)
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hh (sub_nonpos.mpr hj)) hg)
  obtain ⟨he,hs,hc⟩:=hm
  have hv:1≤J x y z:=(v.ratio hz).1 he
  simp only [dir,↓reduceIte,one_mul]
  exact add_nonneg (sub_nonneg.mpr (hc.trans (le_mul_of_one_le_left hs hv)))
    (mul_nonneg (mul_nonneg hh (sub_nonneg.mpr hv)) hg)
theorem turns (hc:0<C) (hm:Move e p x y s h) (ht:Turns (F p C x s)) (hh:0<dir e*h):Turns (F p C y h):=by
  have h₀: -(b x-0)*(c x+0)≤0:=by simpa using (mul_pos v.old.gap v.old.cp).le
  have hg:=v.flow hm (by norm_num: -1≤(0:ℝ)) v.old.gap h₀
  simp only [compare,d,mul_zero,zero_mul,zero_add,sub_zero] at hg
  have hv:h^2≤(J x y 0*s)^2:=by
    cases e <;> simp [dir] at hg hh <;>nlinarith only [hh,hg]
  have hj:=v.pos (z:=0) (by norm_num)
  have he:=v.sq (z:=0) (by norm_num)
  simp only [add_zero] at he
  unfold Turns at ht ⊢
  rw [trace hc v.old,disc hc v.old] at ht
  rw [trace hc v.now,disc hc v.now]
  unfold V at ht ⊢
  rw [←v.same,←v.floor,←he]
  linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg C),mul_lt_mul_of_pos_left ht (sq_pos_of_pos hj)]
end Twin
end Chambers.Skies.Median.Coast.Wave.Tide