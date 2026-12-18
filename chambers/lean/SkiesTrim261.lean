import SkiesInhibit261

/-! A finite secant perturbation. Choosing the new reciprocal
ordinates directly avoids a differential equation for the motion. -/
open Set Function
noncomputable section
namespace Chambers.Skies
structure Trim where
  w : Trine.Data
  b : ℝ
  c : ℝ

namespace Trim
variable (r : Trim)
def j := r.w.A*r.w.v+r.w.B*r.w.C
def gap := r.w.A-r.w.v-r.w.B-r.w.C
def mid (x : ℝ) := r.j+r.gap*x
def weight := r.mid r.w.B*r.mid r.w.C/(r.mid r.b*r.mid r.c)
def u := (r.w.B*r.w.C-r.weight*r.b*r.c)/r.j
def t := (r.w.B+r.w.C+r.u*r.gap-r.weight*(r.b+r.c))/r.j
def d := 1-r.u
def e := r.t/r.d
def a := (1+r.w.A*r.e)*(1-r.w.v*r.e)
def delta := r.w.A*r.w.v*r.e-r.u*(r.w.A-r.w.v)
def quad (y : ℝ) := (1-r.w.B*y)*(1-r.w.C*y)+(r.t-r.u*y)*(r.gap+r.j*y)

structure Ok : Prop where
  root : r.w.Roots
  b : r.b∈Icc 0 r.w.B
  c : r.c∈Icc 0 r.w.C

namespace Ok
variable {r} (h : r.Ok) {x : ℝ}
include h

theorem jp : 0<r.j := add_pos (mul_pos h.root.posA h.root.v) (mul_pos h.root.posB h.root.hC)
theorem midB : 0<r.mid r.w.B := by
  unfold mid j gap
  linarith only [mul_pos (sub_pos.mpr h.root.hA) (add_pos h.root.v h.root.posB)]
theorem mid_pos (hp : 0≤x) (hx : x≤r.w.B) : 0<r.mid x := by
  rcases le_total 0 r.gap with he|he
  · exact add_pos_of_pos_of_nonneg h.jp (mul_nonneg he hp)
  exact h.midB.trans_le (add_le_add_right (mul_le_mul_of_nonpos_left hx he) r.j)
theorem mc : 0<r.mid r.c := h.mid_pos h.c.1 (h.c.2.trans h.root.hB.le)
theorem mb : 0<r.mid r.b := h.mid_pos h.b.1 h.b.2
theorem mc' : 0<r.mid r.w.C := h.mid_pos h.root.hC.le h.root.hB.le
theorem wp : 0<r.weight := div_pos (mul_pos h.midB h.mc') (mul_pos h.mb h.mc)
theorem times : r.weight*(r.mid r.b*r.mid r.c)=r.mid r.w.B*r.mid r.w.C := div_mul_cancel₀ _ (mul_pos h.mb h.mc).ne'
theorem us : r.u*r.j=r.w.B*r.w.C-r.weight*r.b*r.c := div_mul_cancel₀ _ h.jp.ne'
theorem ts : r.t*r.j=r.w.B+r.w.C+r.u*r.gap-r.weight*(r.b+r.c) := div_mul_cancel₀ _ h.jp.ne'
theorem ws : 1+r.t*r.gap=r.weight := by
  have he := h.times
  unfold mid at he
  apply mul_right_cancel₀ (pow_ne_zero 2 h.jp.ne')
  linear_combination -he + r.j*r.gap*h.ts+r.gap^2*h.us

theorem factor (y : ℝ) : r.quad y=r.weight*(1-r.b*y)*(1-r.c*y) := by
  unfold quad;linear_combination h.ws+y*h.ts-y^2*h.us

theorem ratio : r.weight*r.b*r.c=(r.mid r.w.B*r.b/r.mid r.b)*(r.mid r.w.C*r.c/r.mid r.c) := by
  unfold weight;ring
theorem rb : r.mid r.w.B*r.b/r.mid r.b≤r.w.B := by
  apply (div_le_iff₀ h.mb).mpr;unfold mid;linarith only [mul_le_mul_of_nonneg_left h.b.2 h.jp.le]
theorem rc : r.mid r.w.C*r.c/r.mid r.c≤r.w.C := by
  apply (div_le_iff₀ h.mc).mpr;unfold mid;linarith only [mul_le_mul_of_nonneg_left h.c.2 h.jp.le]
theorem uc : 0≤r.u := by
  apply div_nonneg _ h.jp.le
  rw [sub_nonneg,h.ratio]
  exact mul_le_mul h.rb h.rc (div_nonneg (mul_nonneg h.mc'.le h.c.1) h.mc.le) h.root.posB.le
theorem up (hc : 0<r.c) (hb : r.b<r.w.B) : 0<r.u := by
  apply div_pos _ h.jp
  rw [sub_pos,h.ratio]
  have he : r.mid r.w.B*r.b/r.mid r.b<r.w.B := by
    apply (div_lt_iff₀ h.mb).mpr;unfold mid;linarith only [mul_lt_mul_of_pos_left hb h.jp]
  exact mul_lt_mul he h.rc (div_pos (mul_pos h.mc' hc) h.mc) h.root.posB.le
theorem dp : 0<r.d := by
  apply sub_pos.mpr
  apply (div_lt_one h.jp).mpr
  unfold j
  linarith only [mul_nonneg (mul_nonneg h.wp.le h.b.1) h.c.1,mul_pos h.root.posA h.root.v]

theorem span : r.u≤r.w.B*r.t := by
  have he := h.factor (1/r.w.B)
  unfold quad at he
  field_simp [h.root.posB.ne'] at he
  have hw := mul_nonneg (mul_nonneg h.wp.le (sub_nonneg.mpr h.b.2)) (sub_nonneg.mpr (h.c.2.trans h.root.hB.le))
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ h.midB
  unfold mid;linarith only [he,hw]

theorem tc : 0≤r.t := nonneg_of_mul_nonneg_right (h.uc.trans h.span) h.root.posB
theorem ec : 0≤r.e := div_nonneg h.tc h.dp.le
theorem te : r.t=r.d*r.e := by unfold e;field_simp [h.dp.ne']
theorem ev : r.w.v*r.e<1 := by
  have he := h.factor (-1/r.w.v)
  unfold quad at he
  field_simp [h.root.v.ne'] at he
  have hx := mul_pos (mul_pos h.wp (add_pos_of_pos_of_nonneg h.root.v h.b.1)) (add_pos_of_pos_of_nonneg h.root.v h.c.1)
  have hv : 0<r.d-r.w.v*r.t := by
    apply pos_of_mul_pos_left _ (mul_pos (add_pos h.root.v h.root.posB) (add_pos h.root.v h.root.hC)).le
    unfold gap j at he;unfold d;linarith only [hx,he]
  rw [h.te] at hv
  exact sub_pos.mp (pos_of_mul_pos_right (show 0<r.d*(1-r.w.v*r.e) by linarith only [hv]) h.dp.le)
theorem ea : 0<1+r.w.A*r.e := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg h.root.posA.le h.ec)
theorem plus (hx : 0≤x) : 0<1+x*r.e := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hx h.ec)
theorem ap : 0<r.a := mul_pos h.ea (sub_pos.mpr h.ev)
end Ok
end Trim
end Chambers.Skies