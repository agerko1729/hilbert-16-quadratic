/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import AscendSourceVariation261
import FourCycles.JointTaylor
import Lean

/-!
Physical variation of unmodified Y and of the two pressure moments.
The source and sink parameter ranges are explicit in domain. The two
final declarations apply directly at one higher contact or two
distinct neutrals. For either denominator the numerator is the same.
This file also treats the interpolating integrand w y^i Q with 0 ≤ i ≤ 1.

The proof uses FourCycles at commit 6d37592575d94f88fe62dfdfc4c5bff25506a7fd.
The only changes to reused kernel terms are the new coefficient domain
and references to corresponding lemmas. In two identities a nonzero
coefficient suffices. The proof of this replaces an appeal to positivity.
All terms are submitted to the kernel, including the renamed declarations.

No statement here compares an orbit with a singular circuit.
-/

namespace ChamberClock
open Set Filter FourCycles FourCycles.Variation
open scoped Topology
noncomputable section

variable {p : Params} {σ : ℝ}

theorem gain {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, 0 < deriv f t) : f a < f b :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) hf (by rwa [interior_Icc])
    (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab

theorem drop {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, deriv f t < 0) : f b < f a :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _) hf (by rwa [interior_Icc])
    (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab

theorem clock_add (w : Wing p σ) (t : ℝ) : w.clock t+w.c = w.V t/w.span := by
  unfold Wing.clock Wing.c
  ring

theorem clock_upper (w : Wing p σ) {t : ℝ} (ht : t ∈ Icc w.a w.b) : 0 < w.clock t+w.c :=
  (clock_add w t).symm ▸ div_pos (w.pos t ht) w.span_pos

structure Score (w : Wing p σ) (K : ℝ → ℝ) where
  F : ℝ → ℝ
  cont : ContinuousOn F (Icc w.a w.b)
  rate : ∀ t ∈ Ioo w.a w.b, HasDerivAt F ((σ*K (w.Y t))*deriv w.clock t) t

namespace Score
variable {w : Wing p σ} {K : ℝ → ℝ} (u : Score w K)
def step := u.F ∘ w.time
def value := u.step 1 - u.step 0
theorem continuous : ContinuousOn u.step (Icc 0 1) := u.cont.comp w.inverse.cont w.inverse.closed
theorem slope {t : ℝ} (ht : t ∈ Ioo 0 1) : HasDerivAt u.step (σ*K (w.Y (w.time t))) t := by
  have hu := w.inverse.interior ht
  have hv := Ioo_subset_Icc_self hu
  have hn := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul (w.sign _ hu).ne'))
    (w.pos _ hv).ne') w.span_pos.ne'
  convert! (u.rate _ hu).comp t (w.time_rate ht) using 1
  simp only [Wing.time,(w.clock_rate _ hv).deriv,mul_assoc,mul_inv_cancel₀ hn,mul_one]
theorem lower {w : Wing p (-1)} (u : Score w K) : u.value = u.F w.b-u.F w.a := by
  simp only [value,step,Function.comp_apply,(w.lower_end rfl).1,(w.lower_end rfl).2]
end Score

structure Dip (w : Wing p (-1)) where
  t : ℝ
  inside : t ∈ Ioo w.a w.b
  down : ∀ u ∈ Ioo w.a t, w.Q u < 0
  up : ∀ u ∈ Ioo t w.b, 0 < w.Q u
  turn : w.Q t = 0

namespace Dip
variable {w : Wing p (-1)} (v : Dip w)

def low := w.Y v.t
theorem low_pos : 0 < v.low := w.upper _ (Ioo_subset_Icc_self v.inside)
theorem low_lt : v.low < p.A := by simpa [low] using w.outside _ v.inside
theorem first : Icc w.a v.t ⊆ Icc w.a w.b := Icc_subset_Icc_right v.inside.2.le
theorem last : Icc v.t w.b ⊆ Icc w.a w.b := Icc_subset_Icc_left v.inside.1.le
theorem decreasing : StrictAntiOn w.Y (Icc w.a v.t) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (w.yc.mono v.first) ?_
  rw [interior_Icc]
  exact fun u hu => (w.motion _ (v.first (Ioo_subset_Icc_self hu))).deriv.symm ▸ v.down _ hu
theorem increasing : StrictMonoOn w.Y (Icc v.t w.b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (w.yc.mono v.last) ?_
  rw [interior_Icc]
  exact fun u hu => (w.motion _ (v.last (Ioo_subset_Icc_self hu))).deriv.symm ▸ v.up _ hu
def d : DoubleParams.Pullback w.Y w.a v.t v.low p.A :=
  (DoubleParams.Pullback.of_anti v.inside.1.le (w.yc.mono v.first) v.decreasing w.starts rfl).some
def u : DoubleParams.Pullback w.Y v.t w.b v.low p.A :=
  (DoubleParams.Pullback.of_mono v.inside.2.le (w.yc.mono v.last) v.increasing rfl w.ends).some
def before := w.clock ∘ v.d.x
def after := w.clock ∘ v.u.x
def width := v.after - v.before
def gap (f : ℝ → ℝ) := f ∘ v.u.x - f ∘ v.d.x

theorem din {y : ℝ} (hy : y ∈ Ioo v.low p.A) : v.d.x y ∈ Ioo w.a w.b :=
  ⟨(v.d.interior hy).1,(v.d.interior hy).2.trans v.inside.2⟩
theorem uin {y : ℝ} (hy : y ∈ Ioo v.low p.A) : v.u.x y ∈ Ioo w.a w.b :=
  ⟨v.inside.1.trans (v.u.interior hy).1,(v.u.interior hy).2⟩
theorem dclosed : MapsTo v.d.x (Icc v.low p.A) (Icc w.a w.b) := fun _ hy => v.first (v.d.closed hy)
theorem uclosed : MapsTo v.u.x (Icc v.low p.A) (Icc w.a w.b) := fun _ hy => v.last (v.u.closed hy)
theorem gap_cont {f : ℝ → ℝ} (hc : ContinuousOn f (Icc w.a w.b)) :
    ContinuousOn (v.gap f) (Icc v.low p.A) := (hc.comp v.u.cont v.uclosed).sub (hc.comp v.d.cont v.dclosed)
theorem clockcont (w : Wing p σ) : ContinuousOn w.clock (Icc w.a w.b) :=
  fun _ ht => (w.clock_rate _ ht).continuousAt.continuousWithinAt
theorem beforecont : ContinuousOn v.before (Icc v.low p.A) := (clockcont _).comp v.d.cont v.dclosed
theorem widthcont : ContinuousOn v.width (Icc v.low p.A) := v.gap_cont (clockcont _)
theorem gap_start (f : ℝ → ℝ) : v.gap f v.low = 0 := by
  change f (v.u.x (w.Y v.t)) - f (v.d.x (w.Y v.t)) = 0
  rw [v.u.left _ (left_mem_Icc.mpr v.inside.2.le),v.d.left _ (right_mem_Icc.mpr v.inside.1.le),sub_self]
theorem before_end : v.before p.A = 0 := by
  have he := v.d.left _ (left_mem_Icc.mpr v.inside.1.le)
  rw [w.starts] at he
  simp only [before,Function.comp_apply,he,(w.clock_ends_lower rfl).1]
theorem gap_end (f : ℝ → ℝ) : v.gap f p.A = f w.b - f w.a := by
  have he := v.d.left _ (left_mem_Icc.mpr v.inside.1.le)
  have hh := v.u.left _ (right_mem_Icc.mpr v.inside.2.le)
  rw [w.starts] at he
  rw [w.ends] at hh
  simp only [gap,Pi.sub_apply,Function.comp_apply,he,hh]
theorem top : v.width p.A = 1 := by
  change v.gap w.clock p.A = 1
  rw [v.gap_end,(w.clock_ends_lower rfl).1,(w.clock_ends_lower rfl).2,sub_zero]
theorem wide {y : ℝ} (hy : y ∈ Ioo v.low p.A) : 0 < v.width y :=
  sub_pos.mpr (w.clock_inc rfl (Ioo_subset_Icc_self (v.din hy)) (Ioo_subset_Icc_self (v.uin hy))
    ((v.d.interior hy).2.trans (v.u.interior hy).1))

theorem rates {y : ℝ} (hy : y ∈ Ioo v.low p.A) :
    HasDerivAt v.before (-p.h y*(v.before y+w.c)/w.Q (v.d.x y)) y ∧
    HasDerivAt v.after (-p.h y*(v.after y+w.c)/w.Q (v.u.x y)) y := by
  have he := Ioo_subset_Icc_self hy
  have rate {a b : ℝ} (i : DoubleParams.Pullback w.Y a b v.low p.A)
      (hx : i.x y ∈ Icc w.a w.b) (hn : w.Q (i.x y) ≠ 0) :
      HasDerivAt (w.clock ∘ i.x) (-p.h y*(w.clock (i.x y)+w.c)/w.Q (i.x y)) y := by
    convert! (w.clock_rate _ hx).comp y (i.deriv hy (w.motion _ hx) hn) using 1
    rw [i.right _ he,clock_add]
    ring
  exact ⟨rate v.d (v.dclosed he) (v.down _ (v.d.interior hy)).ne,
    rate v.u (v.uclosed he) (v.up _ (v.u.interior hy)).ne'⟩

theorem widthD {y : ℝ} (hy : y ∈ Ioo v.low p.A) :
    HasDerivAt v.width (-p.h y*((v.after y+w.c)/w.Q (v.u.x y) + (v.before y+w.c)/(-w.Q (v.d.x y)))) y := by
  obtain ⟨ha,hb⟩ := v.rates hy
  exact (hb.sub ha).congr_deriv (by ring)

theorem gapD {f K : ℝ → ℝ} (hf : ∀ t ∈ Ioo w.a w.b, HasDerivAt f (K (w.Y t)*deriv w.clock t) t)
    {y : ℝ} (hy : y ∈ Ioo v.low p.A) : HasDerivAt (v.gap f) (K y*deriv v.width y) y := by
  have he := Ioo_subset_Icc_self hy
  have hd := v.d.deriv hy (w.motion _ (v.dclosed he)) (v.down _ (v.d.interior hy)).ne
  have hu := v.u.deriv hy (w.motion _ (v.uclosed he)) (v.up _ (v.u.interior hy)).ne'
  have hz := ((w.clock_rate _ (v.uclosed he)).differentiableAt.hasDerivAt.comp y hu).sub
    ((w.clock_rate _ (v.dclosed he)).differentiableAt.hasDerivAt.comp y hd)
  change HasDerivAt v.width _ y at hz
  convert! ((hf _ (v.uin hy)).comp y hu).sub ((hf _ (v.din hy)).comp y hd) using 1
  rw [hz.deriv,v.u.right _ he,v.d.right _ he]
  ring

end Dip

variable {i o : Wing p (-1)}

def Far (i o : Wing p (-1)) := ∀ s ∈ Icc i.a i.b, ∀ t ∈ Icc o.a o.b,
  i.Y s = o.Y t → 0 < o.Q t*(o.Q t-i.Q s)

namespace Dip
variable (a : Dip i) (b : Dip o) (h : Far i o)
include h

theorem deeper : b.low < a.low := by
  by_contra! hn
  have hx : b.low ∈ Icc a.low p.A := ⟨hn,b.low_lt.le⟩
  have hh := h _ (a.dclosed hx) _ (Ioo_subset_Icc_self b.inside) (a.d.right _ hx)
  rw [b.turn,zero_mul] at hh
  exact (lt_irrefl _ hh)

theorem speeds {y : ℝ} (hy : y ∈ Ioo a.low p.A) :
    o.Q (b.d.x y) < i.Q (a.d.x y) ∧ i.Q (a.u.x y) < o.Q (b.u.x y) := by
  have hz : y ∈ Ioo b.low p.A := ⟨(a.deeper b h).trans hy.1,hy.2⟩
  have hi := Ioo_subset_Icc_self hy
  have ho := Ioo_subset_Icc_self hz
  have hd := h _ (a.dclosed hi) _ (b.dclosed ho) ((a.d.right _ hi).trans (b.d.right _ ho).symm)
  have hu := h _ (a.uclosed hi) _ (b.uclosed ho) ((a.u.right _ hi).trans (b.u.right _ ho).symm)
  exact ⟨sub_neg.mp (neg_of_mul_pos_right hd (b.down _ (b.d.interior hz)).le),
    sub_pos.mp (pos_of_mul_pos_right hu (b.up _ (b.u.interior hz)).le)⟩

omit h in
theorem force {y : ℝ} (hy : y ∈ Ioo a.low p.A) : 0 < -p.h y := by
  have hv := a.low_pos.trans hy.1
  exact neg_pos.mpr (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hy.2) (by linarith)) hv)

omit h in
theorem before_pos {y : ℝ} (hy : y ∈ Icc a.low p.A) : 0 < a.before y+i.c :=
  clock_upper i (a.dclosed hy)

omit h in
theorem logD {y : ℝ} (hy : y ∈ Ioo a.low p.A) :
    HasDerivAt (fun z => Real.log (a.before z+i.c)) (-p.h y/i.Q (a.d.x y)) y := by
  have hh := a.before_pos (Ioo_subset_Icc_self hy)
  convert! (((a.rates hy).1.add_const i.c).log hh.ne') using 1
  field_simp

omit h in
theorem logC : ContinuousOn (fun z => Real.log (a.before z+i.c)) (Icc a.low p.A) :=
  (a.beforecont.add continuousOn_const).log (fun _ hy => (a.before_pos hy).ne')

theorem earlier (hd : o.c ≤ i.c) {y : ℝ} (hy : y ∈ Ioo a.low p.A) :
    b.before y+o.c < a.before y+i.c := by
  have hz : y ∈ Ioo b.low p.A := ⟨(a.deeper b h).trans hy.1,hy.2⟩
  have hc := (b.logC.mono (Icc_subset_Icc_left hz.1.le)).sub (a.logC.mono (Icc_subset_Icc_left hy.1.le))
  have hb := gain hy.2 hc (by
    intro t ht
    have hi : t ∈ Ioo a.low p.A := ⟨hy.1.trans ht.1,ht.2⟩
    have ho : t ∈ Ioo b.low p.A := ⟨hz.1.trans ht.1,ht.2⟩
    rw [((b.logD ho).sub (a.logD hi)).deriv]
    have hn := a.down _ (a.d.interior hi)
    have he := div_lt_div_of_pos_left (a.force hi) (neg_pos.mpr hn) (neg_lt_neg (a.speeds b h hi).1)
    rw [div_neg,div_neg,neg_lt_neg_iff] at he
    exact sub_pos.mpr he)
  simp only [Pi.sub_apply,a.before_end,b.before_end,zero_add] at hb
  have hh : Real.log o.c ≤ Real.log i.c := Real.log_le_log (div_pos o.lower_pos o.span_pos) hd
  exact (Real.log_lt_log_iff (b.before_pos (Ioo_subset_Icc_self hz))
    (a.before_pos (Ioo_subset_Icc_self hy))).mp (by linarith only [hh,hb])

def difference (r : ℝ) (y : ℝ) := b.width y-r*a.width y

theorem diffD {r y : ℝ} (hy : y ∈ Ioo a.low p.A) :
    HasDerivAt (a.difference b r) (deriv b.width y-r*deriv a.width y) y := by
  have hz : y ∈ Ioo b.low p.A := ⟨(a.deeper b h).trans hy.1,hy.2⟩
  exact (b.widthD hz).differentiableAt.hasDerivAt.sub ((a.widthD hy).differentiableAt.hasDerivAt.const_mul r)

theorem diff_neg (hb : o.c ≤ i.c) {r y : ℝ} (hr : 1 ≤ r) (hy : y ∈ Ioo a.low p.A)
    (hc : a.difference b r y ≤ 0) : deriv (a.difference b r) y < 0 := by
  have hz : y ∈ Ioo b.low p.A := ⟨(a.deeper b h).trans hy.1,hy.2⟩
  have hv := a.before_pos (Ioo_subset_Icc_self hy)
  have h₁ := (a.earlier b h hb hy).trans_le (le_mul_of_one_le_left hv.le hr)
  have h₂ : b.after y+o.c < r*(a.after y+i.c) := by
    change b.after y-b.before y-r*(a.after y-a.before y) ≤ 0 at hc
    linarith only [h₁,hc]
  have aux {u v s t : ℝ} (hu : 0 < u) (huv : u < r*v) (hs : 0 < s) (hst : s < t) :
      u/t < r*(v/s) := by
    rw [←mul_div_assoc]
    exact (div_lt_div_of_pos_left hu hs hst).trans (div_lt_div_of_pos_right huv hs)
  have ht := a.speeds b h hy
  have hd := aux (b.before_pos (Ioo_subset_Icc_self hz)) h₁ (neg_pos.mpr (a.down _ (a.d.interior hy))) (neg_lt_neg ht.1)
  have hp : 0 < b.after y+o.c := clock_upper o (b.uclosed (Ioo_subset_Icc_self hz))
  have hu := aux hp h₂ (a.up _ (a.u.interior hy)) ht.2
  have hh := mul_lt_mul_of_pos_left (add_lt_add hu hd) (a.force hy)
  rw [(a.diffD b h hy).deriv,(a.widthD hy).deriv,(b.widthD hz).deriv]
  linarith only [hh]

theorem diff_cont (r : ℝ) : ContinuousOn (a.difference b r) (Icc a.low p.A) :=
  (b.widthcont.mono (Icc_subset_Icc_left (a.deeper b h).le)).sub (continuousOn_const.mul a.widthcont)

theorem crossing (hd : o.c ≤ i.c) {r : ℝ} (hr : 1 < r) :
    ∃ l ∈ Ioo a.low p.A, a.difference b r l = 0 ∧
      (∀ y ∈ Ioo a.low l, 0 < a.difference b r y) ∧
      (∀ y ∈ Ioo l p.A, a.difference b r y < 0) := by
  let F := a.difference b r
  have hz : 0 < F a.low := by
    change 0 < b.width a.low - r * a.gap i.clock a.low
    rw [a.gap_start,mul_zero,sub_zero]
    exact b.wide ⟨a.deeper b h,a.low_lt⟩
  have hn : F p.A < 0 := by simp [F,difference,b.top,a.top,hr]
  obtain ⟨l,hl,he⟩ := intermediate_value_Icc' a.low_lt.le (a.diff_cont b h r) ⟨hn.le,hz.le⟩
  have hl' : l ∈ Ioo a.low p.A :=
    ⟨hl.1.lt_of_ne (fun e => hz.ne' (e ▸ he)),hl.2.lt_of_ne (fun e => hn.ne (e ▸ he))⟩
  have test {u v : ℝ} (hu : a.low < u) (hv : v < p.A) (huv : u < v) (hh : F u ≤ 0) : F v < 0 := by
    have hs : Icc u v ⊆ Ioo a.low p.A := fun _ hx => ⟨hu.trans_le hx.1,hx.2.trans_lt hv⟩
    apply neg_pos.mp
    refine Excursion.upcross (f := -F) huv
      (fun _ hx => (a.diffD b h (hs hx)).neg.differentiableAt) ?_ (neg_nonneg.mpr hh)
    intro t ht hx
    rw [((a.diffD b h (hs ht)).differentiableAt.hasDerivAt.neg).deriv]
    exact neg_pos.mpr (a.diff_neg b h hd hr.le (hs ht) (neg_eq_zero.mp hx).le)
  refine ⟨l,hl',he,?_,fun y hy => test hl'.1 hy.2 hy.1 he.le⟩
  intro y hy
  by_contra! hh
  exact (test hy.1 hl'.2 hy.2 hh).ne he

omit h in
theorem bottom {K : ℝ → ℝ} (f : Score i K) {z : ℝ} (hz : z ∈ Ioo a.low p.A)
    (hc : StrictAntiOn K (Icc a.low z)) :
    a.gap f.F z < -K z*a.width z := by
  have hd := a.d.interior hz
  have hu := a.u.interior hz
  have hs : Icc (a.d.x z) (a.u.x z) ⊆ Icc i.a i.b := Icc_subset_Icc hd.1.le hu.2.le
  have hj (s : ℝ) (hv : s ∈ Ioo (a.d.x z) (a.u.x z)) : i.Y s ∈ Ico a.low z := by
    rcases le_total s a.t with he|he
    · have hr : s ∈ Icc i.a a.t := ⟨(hd.1.trans hv.1).le,he⟩
      have hh := a.decreasing (Ioo_subset_Icc_self hd) hr hv.1
      rw [a.d.right _ (Ioo_subset_Icc_self hz)] at hh
      exact ⟨a.decreasing.antitoneOn hr (right_mem_Icc.mpr a.inside.1.le) he,hh⟩
    have hr : s ∈ Icc a.t i.b := ⟨he,(hv.2.trans hu.2).le⟩
    have hh := a.increasing hr (Ioo_subset_Icc_self hu) hv.2
    rw [a.u.right _ (Ioo_subset_Icc_self hz)] at hh
    exact ⟨a.increasing.monotoneOn (left_mem_Icc.mpr a.inside.2.le) hr he,hh⟩
  let J := fun t => f.F t+K z*i.clock t
  have he : J (a.u.x z) < J (a.d.x z) := by
    refine drop (hd.2.trans hu.1) ((f.cont.add (continuousOn_const.mul (clockcont i))).mono hs) ?_
    intro t ht
    have ht' : t ∈ Ioo i.a i.b := ⟨hd.1.trans ht.1,ht.2.trans hu.2⟩
    have hp := i.clock_rate t (Ioo_subset_Icc_self ht')
    have hk := hj t ht
    have hK := hc ⟨hk.1,hk.2.le⟩ (right_mem_Icc.mpr hz.1.le) hk.2
    have hs' : 0 < -p.h (i.Y t) := by simpa using i.sign _ ht'
    have hp' : 0 < deriv i.clock t := hp.deriv.symm ▸ div_pos (mul_pos hs' (i.pos _ (Ioo_subset_Icc_self ht'))) i.span_pos
    have hm := (f.rate t ht').add (hp.differentiableAt.hasDerivAt.const_mul (K z))
    change HasDerivAt J _ t at hm
    rw [hm.deriv]
    linarith only [mul_lt_mul_of_pos_right hK hp']
  simp only [gap,width,after,before,Pi.sub_apply,Function.comp_apply,J] at *
  linarith only [he]

include b in
theorem lower_compare (hd : o.c ≤ i.c) {r : ℝ} (hr : 1 < r) :
    ∃ l ∈ Ioo a.low p.A, ∀ (K : ℝ → ℝ), K l = 0 →
      (∀ t ∈ Ioo l p.A, K t < 0) →
      (∀ t ∈ Ioo 0 p.A, DifferentiableAt ℝ K t) →
      (∀ t ∈ Ioo 0 l, deriv K t < 0) →
      ∀ (f : Score i K) (g : Score o K), g.value < r*f.value := by
  obtain ⟨l,hl,h₀,hs,ht⟩ := a.crossing b h hd hr
  refine ⟨l,hl,?_⟩
  intro K hk hn hK hK' f g
  let J := fun y => b.gap g.F y - r*a.gap f.F y
  let H := a.difference b r
  have hy := a.deeper b h
  have hc : ContinuousOn J (Icc a.low p.A) :=
    ((b.gap_cont g.cont).mono (Icc_subset_Icc_left hy.le)).sub (continuousOn_const.mul (a.gap_cont f.cont))
  have hJ (y : ℝ) (hm : y ∈ Ioo a.low p.A) : HasDerivAt J (-K y*deriv H y) y := by
    have he : y ∈ Ioo b.low p.A := ⟨hy.trans hm.1,hm.2⟩
    have hi := a.gapD (K := fun y => -1*K y) f.rate hm
    have ho := b.gapD (K := fun y => -1*K y) g.rate he
    convert! ho.sub (hi.const_mul r) using 1
    rw [(a.diffD b h hm).deriv]
    ring
  have top' : J p.A < J l := by
    refine drop hl.2 (hc.mono (Icc_subset_Icc_left hl.1.le)) ?_
    intro y he
    have hm : y ∈ Ioo a.low p.A := ⟨hl.1.trans he.1,he.2⟩
    rw [(hJ y hm).deriv]
    exact mul_neg_of_pos_of_neg (neg_pos.mpr (hn y he)) (a.diff_neg b h hd hr.le hm (ht y he).le)
  let I := fun y => J y+K y*H y
  have sub : Icc a.low l ⊆ Icc a.low p.A := Icc_subset_Icc_right hl.2.le
  have cK : ContinuousOn K (Icc b.low l) :=
    fun y he => (hK y ⟨b.low_pos.trans_le he.1,he.2.trans_lt hl.2⟩).continuousAt.continuousWithinAt
  have mid : I l < I a.low := by
    refine drop hl.1 ((hc.mono sub).add ((cK.mono (Icc_subset_Icc_left hy.le)).mul ((a.diff_cont b h r).mono sub))) ?_
    intro y he
    have hm : y ∈ Ioo a.low p.A := ⟨he.1,he.2.trans hl.2⟩
    have ha := a.low_pos.trans he.1
    have h' : DifferentiableAt ℝ H y := (a.diffD b h hm).differentiableAt
    have hv := (hJ y hm).add ((hK y ⟨ha,hm.2⟩).hasDerivAt.mul h'.hasDerivAt)
    change HasDerivAt I _ y at hv
    rw [hv.deriv]
    have ha' : 0 < H y := hs _ he
    linarith only [mul_neg_of_neg_of_pos (hK' y ⟨ha,he.2⟩) ha']
  have ca : StrictAntiOn K (Icc b.low a.low) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (cK.mono (Icc_subset_Icc_right hl.1.le)) ?_
    rw [interior_Icc]
    exact fun y he => hK' y ⟨b.low_pos.trans he.1, he.2.trans hl.1⟩
  have low' : I a.low < 0 := by
    have he : a.width a.low = 0 := a.gap_start i.clock
    simp only [I,J,H,difference,a.gap_start,he,mul_zero,sub_zero]
    linarith only [b.bottom g ⟨hy,a.low_lt⟩ ca]
  have eh : I l = J l := by simp [I,hk]
  rw [eh] at mid
  have hh := top'.trans (mid.trans low')
  simpa only [J,gap_end,Score.lower,sub_neg] using hh

end Dip
end
end ChamberClock

namespace ChamberClock
open Set Filter MeasureTheory FourCycles FourCycles.Variation
open scoped Topology
noncomputable section
variable {p : Params} {σ : ℝ}

def m (p : Params) (b : ℝ) := b - 2*p.q
def level (p : Params) (b y : ℝ) :=
  if m p b = 0 then Real.log y - Real.log p.A else (y^(m p b) - p.A^(m p b)) / (m p b)

theorem level_center (p : Params) (b : ℝ) : level p b p.A = 0 := by simp [level]
theorem levelD (p : Params) (b y : ℝ) (hy : 0 < y) : HasDerivAt (level p b) (y^(m p b-1)) y := by
  unfold level
  split_ifs with h
  · rw [h,zero_sub,Real.rpow_neg_one]
    exact (Real.hasDerivAt_log hy.ne').sub_const _
  exact (((Real.hasDerivAt_rpow_const (p:= m p b) (.inl hy.ne')).sub_const _).div_const _).congr_deriv
    (mul_div_cancel_left₀ _ h)
theorem level_mono (p : Params) (b : ℝ) : StrictMonoOn (level p b) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi _) (fun y hy => (levelD p b y hy).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioi]
  exact fun y hy => (levelD p b y hy).deriv.symm ▸ Real.rpow_pos_of_pos hy _

def face (p : Params) (b y : ℝ) := y^(1-b)/(y-p.A)
def cost (p : Params) (b l y : ℝ) := y^(m p b)*(face p b y-face p b l)

theorem expanded {b l y : ℝ} (hy : 0 < y) (hm : m p b ≠ 0) :
    cost p b l y = pole p y - face p b l * m p b * level p b y - face p b l * p.A^(m p b) := by
  unfold cost pole level face
  rw [ite_eq_right hm, mul_sub,←mul_div_assoc,←Real.rpow_add hy,show m p b + (1-b)=1-2*p.q by unfold m;ring]
  field_simp
  ring
theorem faceD (p : Params) (b y : ℝ) (hy : 0 < y) (he : y ≠ p.A) :
    HasDerivAt (face p b) (-y^(-b)*(b*y+(1-b)*p.A)/(y-p.A)^2) y := by
  refine ((Real.hasDerivAt_rpow_const (p:=1-b) (.inl hy.ne')).div
    ((hasDerivAt_id' y).sub_const p.A) (sub_ne_zero.mpr he)).congr_deriv ?_
  rw [show 1-b-1=-b by ring,show 1-b=1+(-b) by ring,Real.rpow_add hy,Real.rpow_one]
  ring
theorem face_neg (hA : 0 < p.A) {b y : ℝ} (hb : b ∈ Icc 0 1) (hy : 0 < y) (he : y ≠ p.A) :
    deriv (face p b) y < 0 := by
  have hv : 0 < b*y+(1-b)*p.A := by
    rcases hb.1.eq_or_lt with h|h
    · simpa only [←h,zero_mul,sub_zero,one_mul,zero_add] using hA
    exact add_pos_of_pos_of_nonneg (mul_pos h hy) (mul_nonneg (sub_nonneg.mpr hb.2) hA.le)
  rw [(faceD p b y hy he).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (neg_neg_of_pos (Real.rpow_pos_of_pos hy _)) hv) (sq_pos_of_ne_zero (sub_ne_zero.mpr he))

theorem calibrated (hA : 0 < p.A) {b l : ℝ} (hb : b ∈ Icc 0 1) (hm : m p b < 0)
    (hl : l ∈ Ioo 0 p.A) :
    (∀ y ∈ Ioo l p.A, cost p b l y < 0) ∧
    (∀ y ∈ Ioo 0 p.A, DifferentiableAt ℝ (cost p b l) y) ∧
    (∀ y ∈ Ioo 0 l, deriv (cost p b l) y < 0) ∧ StrictAntiOn (cost p b l) (Ioi p.A) ∧
    (∀ y ∈ Ioi p.A, pole p y < cost p b l y) := by
  have hg : StrictAntiOn (face p b) (Ioo 0 p.A) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
      (fun y hy => (faceD p b y hy.1 hy.2.ne).continuousAt.continuousWithinAt) ?_
    rw [interior_Ioo]
    exact fun y hy => face_neg hA hb hy.1 hy.2.ne
  have he : face p b l < 0 := div_neg_of_pos_of_neg (Real.rpow_pos_of_pos hl.1 _) (sub_neg.mpr hl.2)
  have hd (y : ℝ) (hy : 0 < y) (hy' : y ≠ p.A) :
      HasDerivAt (cost p b l)
        (m p b*y^(m p b-1)*(face p b y-face p b l)+y^(m p b)*deriv (face p b) y) y :=
    (Real.hasDerivAt_rpow_const (.inl hy.ne')).mul ((faceD p b y hy hy').differentiableAt.hasDerivAt.sub_const _)
  have neg (y : ℝ) (hy : 0 < y) (hy' : y ≠ p.A) (h : face p b l < face p b y) :
      deriv (cost p b l) y < 0 := by
    rw [(hd y hy hy').deriv]
    exact add_neg (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hm (Real.rpow_pos_of_pos hy _)) (sub_pos.mpr h))
      (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hy _) (face_neg hA hb hy hy'))
  refine ⟨?_,fun y hy => (hd y hy.1 hy.2.ne).differentiableAt,?_,?_,?_⟩
  · intro y hy
    have hw := hl.1.trans hy.1
    exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hw _) (sub_neg.mpr (hg hl ⟨hw,hy.2⟩ hy.1))
  · exact fun y hy => neg y hy.1 (hy.2.trans hl.2).ne (hg ⟨hy.1,hy.2.trans hl.2⟩ hl hy.2)
  · refine strictAntiOn_of_deriv_neg (convex_Ioi _)
      (fun y hy => (hd y (hA.trans hy) hy.ne').continuousAt.continuousWithinAt) ?_
    rw [interior_Ioi]
    exact fun y hy => neg y (hA.trans hy) hy.ne'
      (he.trans (div_pos (Real.rpow_pos_of_pos (hA.trans hy) _) (sub_pos.mpr hy)))
  · intro y hy
    have hp := hA.trans hy
    have heq : y^(m p b)*face p b y = pole p y := by
      unfold pole face
      rw [←mul_div_assoc,←Real.rpow_add hp,show m p b+(1-b)=1-2*p.q by unfold m;ring]
    unfold cost
    rw [mul_sub,heq]
    linarith only [mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hp (m p b)) he]

private theorem integralD {a b t : ℝ} {f : ℝ → ℝ} (hc : ContinuousOn f (Icc a b))
    (ht : t ∈ Ioo a b) : HasDerivAt (fun y => ∫ s in a..y, f s) (f t) t := by
  apply intervalIntegral.integral_hasDerivAt_right
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1.le]
    exact hc.mono (Icc_subset_Icc_right ht.2.le)
  · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hc.mono Ioo_subset_Icc_self) t ht
  · exact hc.continuousAt (Icc_mem_nhds ht.1 ht.2)

namespace Score
variable (w : Wing p σ)
def numerator : Score w (pole p) where
  F := w.N
  cont := continuousOn_const.mul (Wing.integral_cont w.ab.le w.nc)
  rate t ht := by
    have he := Ioo_subset_Icc_self ht
    have hy := w.upper _ he
    have ha := right_ne_zero_of_mul (w.outside _ ht).ne'
    have hh : (w.Y t)^(1-2*p.q) * scale p (w.Y t) = (w.Y t)^2 := by
      rw [scale,←Real.rpow_add hy,show 1-2*p.q+(1+2*p.q)=2 by ring,Real.rpow_two]
    convert! (integralD w.nc ht).const_mul (-σ / w.span) using 1
    rw [(w.clock_rate t he).deriv]
    unfold Wing.V Wing.n Params.h pole
    field_simp
    linear_combination -σ * w.W t / w.span * hh

theorem numvalue : (numerator w).value = w.numerator := by
  change w.N (w.time 1)-w.N (w.time 0) = _
  rcases w.side with h|h
  · obtain ⟨ha,hb⟩ := w.upper_end h
    simp [Wing.N,ha,hb,Wing.numerator,h,div_eq_mul_inv,mul_comm]
  · obtain ⟨ha,hb⟩ := w.lower_end h
    simp [Wing.N,ha,hb,Wing.numerator,h,div_eq_mul_inv,mul_comm]

def integrand (b t : ℝ) := w.W t * w.Y t^b * w.Q t
def correct (b t : ℝ) := w.V t * level p b (w.Y t)
theorem intC (b : ℝ) : ContinuousOn (integrand w b) (Icc w.a w.b) := by
  refine (w.wc.mul ?_).mul w.qcont
  exact fun s hs => (Real.hasDerivAt_rpow_const (p:=b) (.inl (w.upper _ hs).ne')).continuousAt.comp_continuousWithinAt (w.yc s hs)
theorem corD (b : ℝ) (t : ℝ) (ht : t ∈ Icc w.a w.b) :
    HasDerivAt (correct w b) (-p.h (w.Y t)*correct w b t+integrand w b t) t := by
  have hy := w.upper _ ht
  have hh : scale p (w.Y t)*(w.Y t)^(m p b-1) = (w.Y t)^b := by
    rw [scale,←Real.rpow_add hy,show 1+2*p.q+(m p b-1)=b by unfold m;ring]
  convert! (w.rate t ht).mul ((levelD p b _ hy).comp t (w.motion t ht)) using 1
  simp only [correct,Wing.V,Function.comp_apply,integrand]
  linear_combination - w.W t * w.Q t * hh
def mass (b : ℝ) : Score w (level p b) where
  F t := (-σ/w.span) * ((∫ s in w.a..t, integrand w b s) - correct w b t)
  cont := continuousOn_const.mul ((Wing.integral_cont w.ab.le (intC w b)).sub
    (fun t ht => (corD w b t ht).continuousAt.continuousWithinAt))
  rate t ht := by
    have he := Ioo_subset_Icc_self ht
    convert! ((integralD (intC w b) ht).sub (corD w b _ he)).const_mul (-σ/w.span) using 1
    rw [(w.clock_rate t he).deriv,correct]
    ring

theorem denvalue (b : ℝ) : (mass w b).value = (∫ t in w.a..w.b, integrand w b t)/w.span := by
  have ha : correct w b w.a = 0 := by simp [correct,w.starts,level_center]
  have hb : correct w b w.b = 0 := by simp [correct,w.ends,level_center]
  rcases w.side with h|h
  · obtain ⟨hi,hj⟩ := w.upper_end h
    simp [value,step,mass,hi,hj,ha,hb,h,div_eq_mul_inv,mul_comm]
  · obtain ⟨hi,hj⟩ := w.lower_end h
    simp [value,step,mass,hi,hj,ha,hb,h,div_eq_mul_inv,mul_comm]

def corrected (b l : ℝ) (hm : m p b ≠ 0) : Score w (cost p b l) where
  F t := (numerator w).F t - face p b l * m p b * (mass w b).F t - face p b l * p.A^(m p b) * σ * w.clock t
  cont := ((numerator w).cont.sub (continuousOn_const.mul (mass w b).cont)).sub (continuousOn_const.mul (Dip.clockcont w))
  rate t ht := by
    have he := Ioo_subset_Icc_self ht
    convert! (((numerator w).rate t ht).sub (((mass w b).rate t ht).const_mul (face p b l*m p b))).sub
      ((w.clock_rate t he).differentiableAt.hasDerivAt.const_mul (face p b l*p.A^(m p b)*σ)) using 1
    rw [expanded (w.upper _ he) hm]
    ring

theorem newvalue (b l : ℝ) (hm : m p b ≠ 0) :
    (corrected w b l hm).value = (numerator w).value - face p b l * m p b * (mass w b).value -
      face p b l * p.A^(m p b) * σ := by
  have ha : w.clock (w.time 0) = 0 := w.inverse.right _ ⟨le_rfl,zero_le_one⟩
  have hb : w.clock (w.time 1) = 1 := w.inverse.right _ ⟨zero_le_one,le_rfl⟩
  simp only [value,step,Function.comp_apply,corrected,ha,hb]
  ring

end Score

theorem level_zero (hA : 0 < p.A) (hq : 0 < p.q) {y : ℝ} (hy : 0 < y) :
    level p 0 y = base p y := by
  have he : m p 0 = -(2*p.q) := by unfold m;ring
  have hn : m p 0 ≠ 0 := by rw [he];linarith
  rw [level,ite_eq_right hn,he,base,scale,primitive,Real.div_rpow hy.le hA.le,
    Real.rpow_add hy,Real.rpow_one,Real.rpow_neg hy.le,Real.rpow_neg hA.le]
  have ha := Real.rpow_pos_of_pos hA (2*p.q)
  have hz := Real.rpow_pos_of_pos hy (2*p.q)
  field_simp
  ring

def basic (p : Params) := 0 < p.A ∧ 0 < p.q
def stroke (w : Wing p σ) (hp : basic p) : Stroke p σ where
  c := w.c
  pos := div_pos w.lower_pos w.span_pos
  side := w.side
  Y := w.Y ∘ w.time
  Q := w.Q ∘ w.time
  N := (Score.numerator w).step
  H := (Score.mass w 0).step
  ycont := w.yc.comp w.inverse.cont w.inverse.closed
  qcont := w.qcont.comp w.inverse.cont w.inverse.closed
  ncont := (Score.numerator w).continuous
  hcont := (Score.mass w 0).continuous
  upper := fun _ ht => w.upper _ (w.inverse.closed ht)
  starts := by
    rcases w.side with h|h
    · simpa [(w.upper_end h).1] using w.ends
    · simpa [(w.lower_end h).1] using w.starts
  ends := by
    rcases w.side with h|h
    · simpa [(w.upper_end h).2] using w.starts
    · simpa [(w.lower_end h).2] using w.ends
  outside := fun t ht => w.outside _ (w.inverse.interior ht)
  ordinate := w.square_rate
  num := fun t ht => (Score.numerator w).slope ht
  den := by
    intro t ht
    have he := (Score.mass w 0).slope ht
    have hy : 0 < w.Y (w.time t) := w.upper _ (w.inverse.closed (Ioo_subset_Icc_self ht))
    rwa [level_zero hp.1 hp.2 hy] at he

theorem nested_stroke {i o : Wing p σ} {s : ℝ} (u : i.Nested o s) (hp : basic p) :
    (stroke i hp).Nested (stroke o hp) (o.clock s) := by
  have orient {t v : ℝ} (ht : t ∈ Icc o.a o.b) (hv : v ∈ Icc o.a o.b)
      (h : o.clock t ≤ o.clock v) : 0 ≤ σ*(t-v) := by
    rcases o.side with e|e
    · have hl := le_of_not_gt (fun hx : t < v => h.not_gt (o.clock_dec e ht hv hx))
      simp only [e,one_mul,sub_nonneg]
      exact hl
    · have hl := le_of_not_gt (fun hx : v < t => h.not_gt (o.clock_inc e hv ht hx))
      simp only [e,neg_one_mul,neg_nonneg,sub_nonpos]
      exact hl
  refine ⟨u.duration,?_,?_⟩
  · intro t ht y hy hv he
    have hl := orient (o.inverse.closed ht) u.turn (by rwa [o.inverse.right _ ht])
    exact u.out _ (o.inverse.closed ht) _ (i.inverse.closed hy) hl he.symm
  · intro t ht y hy hv he
    have hl := orient u.turn (o.inverse.closed ht) (by rwa [o.inverse.right _ ht])
    exact u.back _ (o.inverse.closed ht) _ (i.inverse.closed hy) (by linarith) he.symm

namespace Score
variable {K L : ℝ → ℝ} {w i o : Wing p σ} {s t c : ℝ}

theorem pos (u : Score w K)
    (hk : ∀ y : ℝ, 0 < y → 0 < σ*(y-p.A) → 0 < σ*K y) : 0 < u.value := by
  refine sub_pos.mpr (gain zero_lt_one u.continuous ?_)
  intro y hy
  rw [(u.slope hy).deriv]
  exact hk _ (w.upper _ (w.inverse.closed (Ioo_subset_Icc_self hy))) (w.outside _ (w.inverse.interior hy))

theorem num_pos (w : Wing p σ) : 0 < (numerator w).value := by
  apply pos
  intro y hy he
  unfold pole
  rw [mul_comm,div_mul_eq_mul_div,mul_div_assoc]
  exact mul_pos (Real.rpow_pos_of_pos hy _) ((div_pos_iff).mpr (mul_pos_iff.mp he))

theorem mass_pos (hp : basic p) (w : Wing p σ) (b : ℝ) : 0 < (mass w b).value := by
  apply pos
  intro y hy hs
  rcases (mul_pos_iff.mp hs) with h|h
  · have he := level_mono p b hp.1 hy (sub_pos.mp h.2)
    rw [level_center] at he
    exact mul_pos h.1 he
  have he := level_mono p b hy hp.1 (sub_neg.mp h.2)
  rw [level_center] at he
  exact mul_pos_of_neg_of_neg h.1 he

theorem less (u : Score i K) (v : Score o L)
    (h : ∀ t ∈ Ioo 0 1, σ*K (i.Y (i.time t)) < σ*L (o.Y (o.time t))) : u.value < v.value := by
  have he := gain zero_lt_one (v.continuous.sub u.continuous) (by
    intro t ht
    rw [((v.slope ht).sub (u.slope ht)).deriv]
    exact sub_pos.mpr (h _ ht))
  simp only [Pi.sub_apply] at he
  unfold value
  linarith

theorem compressed (hp : basic p) (u : i.Nested o s) (b : ℝ) (ha : c ∈ Ioc 0 1)
    (hb : o.c ≤ c*i.c) (ht : t ∈ Ioo 0 1) :
    σ*level p b (i.Y (i.time t)) < σ*level p b (o.Y (o.time (c*t))) := by
  have hd := (nested_stroke u hp).height_compressed ha hb ht
  change σ*(i.Y (i.time t)-p.A) < σ*(o.Y (o.time (c*t))-p.A) at hd
  have hu : c*t ∈ Ioo (0:ℝ) 1 := ⟨mul_pos ha.1 ht.1,(mul_le_of_le_one_left ht.1.le ha.2).trans_lt ht.2⟩
  have hi : 0 < i.Y (i.time t) := i.upper _ (i.inverse.closed (Ioo_subset_Icc_self ht))
  have ho : 0 < o.Y (o.time (c*t)) := o.upper _ (o.inverse.closed (Ioo_subset_Icc_self hu))
  rcases i.side with e|e
  · simp only [e,one_mul,sub_lt_sub_iff_right] at hd ⊢
    exact level_mono p b hi ho hd
  · simp only [e,neg_one_mul,neg_lt_neg_iff,sub_lt_sub_iff_right] at hd ⊢
    exact level_mono p b ho hi hd

theorem greater_mass (hp : basic p) (u : i.Nested o s) (b : ℝ) :
    (mass i b).value < (mass o b).value := by
  apply less
  intro t ht
  simpa using compressed hp u b (c := 1) ⟨zero_lt_one,le_rfl⟩ (by simpa using u.duration) ht

theorem upper_less (hp : basic p) {i o : Wing p 1} (h : i.Nested o s) (hd : StrictAntiOn K (Ioi p.A))
    (u : Score i K) (v : Score o K) : v.value < u.value := by
  apply less
  intro t ht
  have hv := (nested_stroke h hp).height ht
  change 1*(i.Y (i.time t)-p.A) < 1*(o.Y (o.time t)-p.A) at hv
  have hi : p.A < i.Y (i.time t) := by simpa [Wing.time] using i.outside _ (i.inverse.interior ht)
  simp only [one_mul,sub_lt_sub_iff_right] at hv ⊢
  exact hd hi (hi.trans hv) hv

theorem low_pole (hp : basic p) (hq : p.q ≤ 1/2) (h : i.Nested o s) :
    (numerator o).value < (numerator i).value := by
  have dec {y z : ℝ} (hy : 0 < y) (hyz : y < z) (he : p.A ∉ Icc y z) : pole p z < pole p y := by
    have ne (t : ℝ) (ht : t ∈ Icc y z) : t ≠ p.A := fun h => he (h ▸ ht)
    refine drop hyz (fun _ ht => (pole_deriv p (hy.trans_le ht.1) (ne _ ht)).continuousAt.continuousWithinAt) ?_
    intro t ht
    have ha := ne _ (Ioo_subset_Icc_self ht)
    have hv := hy.trans ht.1
    rw [(pole_deriv p hv ha).deriv]
    have hA := hp.1
    have hq' := hp.2
    have he' : 0 ≤ 1-2*p.q := by linarith
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (neg_neg_of_pos (Real.rpow_pos_of_pos hv _)) (by positivity))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr ha))
  apply less
  intro t ht
  have hv := (nested_stroke h hp).height ht
  change σ*(i.Y (i.time t)-p.A) < σ*(o.Y (o.time t)-p.A) at hv
  have hi : 0 < σ*(i.Y (i.time t)-p.A) := i.outside _ (i.inverse.interior ht)
  rcases i.side with e|e
  · simp only [e,one_mul,sub_lt_sub_iff_right,sub_pos] at hv hi ⊢
    exact dec (hp.1.trans hi) hv (fun h => hi.not_ge h.1)
  · simp only [e,neg_one_mul,neg_lt_neg_iff,sub_lt_sub_iff_right,neg_pos,sub_neg] at hv hi ⊢
    exact dec (o.upper _ (o.inverse.closed (Ioo_subset_Icc_self ht))) hv (fun h => hi.not_ge h.2)

end Score
end
end ChamberClock

namespace ChamberClock
open Set Filter FourCycles FourCycles.Variation
open scoped Topology
noncomputable section
variable {p : Params}
def num {σ : ℝ} (w : Wing p σ) := (Score.numerator w).value
def den {σ : ℝ} (b : ℝ) (w : Wing p σ) := (Score.mass w b).value
def total (b : ℝ) (w : Wings p) := den b w.e+den b w.i
def pressure (b : ℝ) (w : Wings p) :=
  (num w.e+w.balance*num w.i)/(den b w.e+w.balance*den b w.i)

theorem total_pos (hp : basic p) (b : ℝ) (w : Wings p) : 0 < total b w :=
  add_pos (Score.mass_pos hp w.e b) (Score.mass_pos hp w.i b)
theorem pressure_pos (hp : basic p) (b : ℝ) (w : Wings p) : 0 < pressure b w :=
  div_pos (add_pos (Score.num_pos w.e) (mul_pos w.balance_pos (Score.num_pos w.i)))
    (add_pos (Score.mass_pos hp w.e b) (mul_pos w.balance_pos (Score.mass_pos hp w.i b)))
theorem neutral_pressure (b : ℝ) (w : Wings p) (hw : w.balance = 1) :
    pressure b w = (num w.e + num w.i)/total b w := by simp [pressure,total,hw]

structure Enclosed (u v : Wings p) : Prop where
  nested : u.Nested v
  faster : Far u.i v.i
  inner : Nonempty (Dip u.i)
  outer : Nonempty (Dip v.i)

namespace Enclosed
variable {u v : Wings p} (h : Enclosed u v)
include h
theorem mass (hp : basic p) (b : ℝ) : total b u < total b v := by
  obtain ⟨⟨s,he⟩,⟨t,hi⟩⟩ := h.nested
  exact add_lt_add (Score.greater_mass hp he b) (Score.greater_mass hp hi b)

/-- The upper numerator needs no dilation coefficient. -/
theorem estimate (hp : basic p) {b : ℝ} (hb : b ∈ Icc 0 1) :
    num v.e + num v.i < num u.e + (total b v/total b u)*num u.i := by
  let r := total b v/total b u
  have hr : 1 < r := (one_lt_div (total_pos hp _ _)).mpr (h.mass hp b)
  obtain ⟨⟨s,he⟩,⟨t,hi⟩⟩ := h.nested
  by_cases hq : p.q ≤ 1/2
  · have he' := Score.low_pole hp hq he
    have hi' := Score.low_pole hp hq hi
    exact add_lt_add he' (hi'.trans_le (le_mul_of_one_le_left (Score.num_pos u.i).le hr.le))
  have hm : m p b < 0 := by unfold m;linarith only [hb.2,lt_of_not_ge hq]
  obtain ⟨a⟩ := h.inner
  obtain ⟨d⟩ := h.outer
  obtain ⟨l,hl,compare⟩ := a.lower_compare d h.faster hi.duration hr
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := calibrated hp.1 hb hm ⟨a.low_pos.trans hl.1,hl.2⟩
  let c := fun {σ : ℝ} (w : Wing p σ) => Score.corrected w b l hm.ne
  have lower := compare _ (by simp [cost]) h₁ h₂ h₃ (c u.i) (c v.i)
  have upper := Score.upper_less hp he h₄ (c u.e) (c v.e)
  have pos : num u.e < (c u.e).value := by
    apply Score.less
    intro y hy
    have hx : p.A < u.e.Y (u.e.time y) := by simpa [Wing.time] using u.e.outside _ (u.e.inverse.interior hy)
    simpa only [one_mul] using h₅ _ hx
  have hz := mul_lt_mul_of_pos_left pos (sub_pos.mpr hr)
  have hd : r * total b u = total b v := div_mul_cancel₀ _ (total_pos hp b u).ne'
  have hx := congrArg (fun x => face p b l * m p b * x) hd
  dsimp only [c] at lower upper hz
  simp only [Score.newvalue] at lower upper hz
  change num v.e + num v.i < num u.e+r*num u.i
  unfold num at hz ⊢
  unfold total den at hx
  linarith only [lower,upper,hz,hx]

theorem strict (hp : basic p) {b : ℝ} (hb : b ∈ Icc 0 1) (hu : u.balance = 1) (hv : v.balance = 1) :
    pressure b v < pressure b u := by
  rw [neutral_pressure b v hv,neutral_pressure b u hu]
  have hr : 1 < total b v / total b u := (one_lt_div (total_pos hp _ _)).mpr (h.mass hp b)
  apply (div_lt_iff₀ (total_pos hp b v)).mpr
  have hz : 0 < num u.e := Score.num_pos _
  have he := (h.estimate hp hb).trans_le (add_le_add_left (le_mul_of_one_le_left hz.le hr.le) _)
  convert! he using 1
  ring

end Enclosed
end
end ChamberClock

namespace ChamberClock
open Set Filter FourCycles FourCycles.Variation
open scoped Topology
noncomputable section
variable {p : Params}

def improvement (w : Wing p 1) (b r a : ℝ) :=
  let H := (Score.mass w b).step
  a*(H r-H 0)-(H (a*r)-H 0)

theorem improves (hp : basic p) {i o : Wing p 1} {b r s a : ℝ} (h : i.Nested o s)
    (ha : a ∈ Ioc 0 1) (hb : o.c ≤ a*i.c) (hr : r ∈ Ioo 0 1) :
    den b i+improvement i b r a < den b o := by
  let u := Score.mass i b
  let v := Score.mass o b
  have he {t : ℝ} (ht : t ∈ Ioo 0 1) : a*t ∈ Ioo (0:ℝ) 1 :=
    ⟨mul_pos ha.1 ht.1,(mul_le_of_le_one_left ht.1.le ha.2).trans_lt ht.2⟩
  let f := fun t => v.step (a*t) - u.step t*a
  have hc : Continuous (fun t : ℝ => a*t) := by fun_prop
  have h₀ : MapsTo (fun t : ℝ => a*t) (Icc 0 1) (Icc 0 1) :=
    fun _ ht => ⟨mul_nonneg ha.1.le ht.1,(mul_le_of_le_one_left ht.1 ha.2).trans ht.2⟩
  have hf : ContinuousOn f (Icc 0 1) :=
    (v.continuous.comp hc.continuousOn h₀).sub (u.continuous.mul continuousOn_const)
  have h₁ := gain hr.1 (hf.mono (Icc_subset_Icc_right hr.2.le)) (by
    intro t ht
    have hx : t ∈ Ioo 0 1 := ⟨ht.1,ht.2.trans hr.2⟩
    have hd := ((v.slope (he hx)).comp t ((hasDerivAt_id t).const_mul a)).sub ((u.slope hx).mul_const a)
    change HasDerivAt f _ t at hd
    rw [hd.deriv,mul_one]
    exact sub_pos.mpr (mul_lt_mul_of_pos_right (Score.compressed hp h b ha hb hx) ha.1))
  have ht := he hr
  have h₂ := gain ht.2 ((v.continuous.sub u.continuous).mono (Icc_subset_Icc_left ht.1.le)) (by
    intro t hx
    have hy : t ∈ Ioo 0 1 := ⟨ht.1.trans hx.1,hx.2⟩
    rw [((v.slope hy).sub (u.slope hy)).deriv]
    apply sub_pos.mpr
    simpa using Score.compressed hp h b (c := 1) ⟨zero_lt_one,le_rfl⟩ (by simpa using h.duration) hy)
  simp only [den,Score.value,improvement,f,v,u,Pi.sub_apply,mul_zero] at *
  linarith only [h₁,h₂]

theorem rate (hp : basic p) (w : Wing p 1) (b : ℝ) :
    ∃ r ∈ Ioo (0:ℝ) 1, ∃ d < 0, HasDerivAt (improvement w b r) d 1 := by
  let u := Score.mass w b
  let h := fun t => level p b (w.Y (w.time t))
  have hc : ContinuousOn h (Icc 0 1) := fun t ht =>
    (levelD p b _ (w.upper _ (w.inverse.closed ht))).continuousAt.comp_continuousWithinAt (f := w.Y ∘ w.inverse.x)
      ((w.yc.comp w.inverse.cont w.inverse.closed) t ht)
  have hD (t : ℝ) (ht : t ∈ Ioo 0 1) : HasDerivAt u.step (h t) t := by simpa [h] using u.slope ht
  have he : h 0 = 0 := by simp [h,(w.upper_end rfl).1,w.ends,level_center]
  have hi : h 1 = 0 := by simp [h,(w.upper_end rfl).2,w.starts,level_center]
  have hz : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  obtain ⟨r,hr,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0,hz⟩ hc
  have pos : 0 < h r := by
    obtain ⟨t,ht,hd⟩ := exists_hasDerivAt_eq_slope u.step h zero_lt_one u.continuous hD
    have hs : 0 < u.step 1 - u.step 0 := Score.mass_pos hp w b
    exact (show 0 < h t by rw [hd];positivity).trans_le (hm (Ioo_subset_Icc_self ht))
  have hr' : r ∈ Ioo (0:ℝ) 1 :=
    ⟨hr.1.lt_of_ne (by intro e; rw [←e,he] at pos; exact lt_irrefl _ pos),
      hr.2.lt_of_ne (by intro e; rw [e,hi] at pos; exact lt_irrefl _ pos)⟩
  have ev := (hc _ hz).eventually (gt_mem_nhds (he.symm ▸ pos))
  rw [eventually_nhdsWithin_iff] at ev
  obtain ⟨l,v,⟨hl,hv⟩,hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp ev
  obtain ⟨k,hk,hk'⟩ := exists_between (lt_min hv hr'.1)
  have hkr := hk'.trans_le (min_le_right _ _)
  have hkv := hk'.trans_le (min_le_left _ _)
  have test {a c : ℝ} (ha : 0 ≤ a) (hb : c ≤ 1) (hab : a < c) :
      ∃ t ∈ Ioo a c, u.step c-u.step a = h t*(c-a) := by
    obtain ⟨t,ht,hd⟩ := exists_hasDerivAt_eq_slope u.step h hab (u.continuous.mono (Icc_subset_Icc ha hb))
      (fun t ht => hD t ⟨ha.trans_lt ht.1,ht.2.trans_le hb⟩)
    exact ⟨t,ht,((eq_div_iff (sub_pos.mpr hab).ne').mp hd).symm⟩
  obtain ⟨t,ht,hg⟩ := test le_rfl (hkr.le.trans hr.2) hk
  obtain ⟨s,hs,hj⟩ := test hk.le hr.2 hkr
  have hlt := hu ⟨hl.trans ht.1,ht.2.trans hkv⟩ ⟨ht.1.le,(ht.2.le.trans hkr.le).trans hr.2⟩
  have hle := hm ⟨hk.le.trans hs.1.le,hs.2.le.trans hr.2⟩
  refine ⟨r,hr',u.step r-u.step 0-h r*r,?_,?_⟩
  · linarith only [hg,hj,mul_lt_mul_of_pos_right hlt hk,mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hkr.le)]
  · have dg := (hD _ hr').comp_of_eq 1 ((hasDerivAt_id (1:ℝ)).mul_const r) (by simp)
    simpa only [one_mul] using!
      ((hasDerivAt_id (1:ℝ)).mul_const (u.step r-u.step 0)).sub (dg.sub_const (u.step 0))

def pad (b : ℝ) := (1+|b-1|)/(1-|b-1|)

theorem padded (hp : basic p) (b : ℝ) (v : Wings p) (h : |v.balance-1| < 1) :
    pressure b v ≤ pad v.balance*((num v.e+num v.i)/total b v) := by
  let q := |v.balance-1|
  have hq : 0 ≤ q := abs_nonneg _
  have hq' : q < 1 := h
  have he : v.balance ≤ 1+q := by unfold q;linarith only [le_abs_self (v.balance-1)]
  have hi : 1-q ≤ v.balance := by unfold q;linarith only [neg_abs_le (v.balance-1)]
  have a : 0 < num v.e := Score.num_pos _
  have c : 0 < num v.i := Score.num_pos _
  have d : 0 < den b v.e := Score.mass_pos hp _ _
  have e : 0 < den b v.i := Score.mass_pos hp _ _
  have f : num v.e+v.balance*num v.i ≤ (1+q)*(num v.e+num v.i) := by
    linarith only [mul_nonneg hq a.le,mul_le_mul_of_nonneg_right he c.le]
  have g : (1-q)*total b v ≤ den b v.e+v.balance*den b v.i := by
    unfold total
    linarith only [mul_nonneg hq d.le,mul_le_mul_of_nonneg_right hi e.le]
  change _ ≤ ((1+q)/(1-q))*_
  rw [div_mul_div_comm]
  exact div_le_div₀ (by positivity) f (mul_pos (sub_pos.mpr hq') (total_pos hp b v)) g

theorem small {f g : ℝ → ℝ} {x K : ℝ} (df : HasDerivAt f 0 x)
    (h : ∀ᶠ y in 𝓝 x, |g y-g x| ≤ K*|f y-f x|) : HasDerivAt g 0 x := by
  rw [hasDerivAt_iff_isLittleO] at df ⊢
  simp only [smul_zero,sub_zero] at df ⊢
  apply Asymptotics.IsBigO.trans_isLittleO _ df
  apply Asymptotics.IsBigO.of_bound K
  simpa only [Real.norm_eq_abs] using h

def Falls (S : ℝ → ℝ) (x : ℝ) := ∃ f : ℝ → ℝ, ∃ d < 0,
  HasDerivAt f d x ∧ f x = S x ∧ ∀ᶠ y in 𝓝[>] x, S y ≤ f y

theorem Falls.deriv {S : ℝ → ℝ} {x : ℝ} (h : Falls S x) (hs : DifferentiableAt ℝ S x) :
    deriv S x < 0 := by
  obtain ⟨f,d,hd,hf,he,hb⟩ := h
  by_contra! hc
  have hv := eventually_nhdsWithin_sign_eq_of_deriv_pos
    ((hs.hasDerivAt.sub hf).deriv.symm ▸ sub_pos.mpr (hd.trans_le hc))
    (show (S-f) x = 0 from sub_eq_zero.mpr he.symm)
  obtain ⟨y,hy,hm,hg⟩ := (hb.and ((hv.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  rw [sign_pos (sub_pos.mpr hg),sign_eq_one_iff] at hm
  exact (sub_pos.mp (show 0 < S y-f y from hm)).not_ge hy

theorem falling_bound {b x d : ℝ} (hp : basic p) (hb : b ∈ Icc 0 1) (u : Wings p)
    {S c f : ℝ → ℝ} (hd : HasDerivAt c d x) (hn : d < 0) (hf : HasDerivAt f 0 x)
    (hu : u.balance = 1) (es : S x = pressure b u) (ec : c x = u.e.c) (ef : f x = 1)
    (he : ∀ᶠ y in 𝓝[>] x, ∃ v : Wings p, Enclosed u v ∧ S y = pressure b v ∧
      v.e.c ≤ c y ∧ c y ≤ c x ∧ f y = v.balance) : Falls S x := by
  obtain ⟨r,hr,q,hq,h⟩ := rate hp u.e b
  have hpos : 0 < u.e.c := div_pos u.e.lower_pos u.e.span_pos
  have eq : c x/u.e.c = 1 := by rw [ec,div_self hpos.ne']
  let D := fun y => total b u+improvement u.e b r (c y/u.e.c)
  have dz : D x = total b u := by simp [D,eq,improvement]
  have hr' := total_pos hp b u
  have hD : 0 < D x := dz.symm ▸ hr'
  let t := q*(d/u.e.c)
  have hrate : HasDerivAt D t x := (h.comp_of_eq x (hd.div_const _) eq.symm).const_add _
  have hp' : 0 < t := mul_pos_of_neg_of_neg hq (div_neg_of_neg_of_pos hn hpos)
  let g := fun y => |f y-1|
  have ez : g x = 0 := by simp [g,ef]
  have dg : HasDerivAt g 0 x := by
    refine small (K:=1) hf ?_
    simp [g,ef]
  have hg : HasDerivAt (fun y => pad (f y)) 0 x := by
    convert! (dg.const_add 1).div (dg.const_sub 1) (by simp [ez]) using 1
    ring
  let B := fun y => pad (f y)*(num u.e/D y+num u.i/total b u)
  have heq : B x = S x := by
    simp only [B,ef,dz,es,neutral_pressure b u hu,add_div]
    simp [pad]
  have he' : 0 < num u.e := Score.num_pos _
  have hd' := ((hasDerivAt_const x (num u.e)).div hrate hD.ne').add_const (num u.i/total b u)
  have hh : HasDerivAt B (-(num u.e*t)/(D x)^2) x := by
    simpa [ef,pad] using! hg.mul hd'
  refine ⟨B,_,div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos he' hp')) (sq_pos_of_pos hD),hh,heq,?_⟩
  have hsmall := dg.continuousAt.eventually (gt_mem_nhds (show g x < 1 by simp [ez]))
  filter_upwards [he,hsmall.filter_mono nhdsWithin_le_nhds,
    (hrate.continuousAt.eventually (lt_mem_nhds hD)).filter_mono nhdsWithin_le_nhds] with y hy hsmall hdy
  obtain ⟨v,hc,hv,hc₁,hc₂,hc₃⟩ := hy
  obtain ⟨⟨s,h₁⟩,⟨t,h₂⟩⟩ := hc.nested
  have hw : 0 < v.e.c := div_pos v.e.lower_pos v.e.span_pos
  have ha : c y/u.e.c ∈ Ioc 0 1 :=
    ⟨div_pos (hw.trans_le hc₁) hpos,(div_le_one hpos).mpr (ec ▸ hc₂)⟩
  have hα : v.e.c ≤ c y/u.e.c*u.e.c := by rwa [div_mul_cancel₀ _ hpos.ne']
  have hL := improves (b := b) hp h₁ ha hα hr
  have hR : den b u.i < den b v.i := Score.greater_mass hp h₂ b
  have hcomp : D y < total b v := by unfold D total; linarith only [hL,hR]
  have he₁ := total_pos hp b v
  have he₂ := hc.estimate hp hb
  have he₃ : (num v.e+num v.i)/total b v < num u.e/total b v+num u.i/total b u := by
    apply (div_lt_iff₀ he₁).mpr
    convert! he₂ using 1
    field_simp
  have he₄ := add_lt_add_left (div_lt_div_of_pos_left he' hdy hcomp) (num u.i/total b u)
  change |f y-1| < 1 at hsmall
  unfold B
  rw [hv,hc₃]
  rw [hc₃] at hsmall
  have hg' : 0 ≤ pad v.balance := by unfold pad;positivity
  exact (padded hp b v hsmall).trans (mul_le_mul_of_nonneg_left (he₃.trans he₄).le hg')

end
end ChamberClock

namespace ChamberClock
open FourCycles FourCycles.Variation FourCycles.Restoration Set Filter MeasureTheory
open scoped Topology
noncomputable section

def upper : ℝ := 1
def angular (p : Params) := 0 < p.q ∧ p.q < 1
def strict (p : Params) := p.α ≠ 0
def admissible (p : Params) := 0 < p.A ∧ angular p ∧ strict p
theorem interior {p : Params} (h : admissible p) : ChamberInterior.basic p := ⟨h.1,h.2.1⟩
theorem coeff_ne {p : Params} (h : admissible p) : κ p ≠ 0 := by
  refine div_ne_zero (neg_ne_zero.mpr ?_) h.1.ne'
  intro hz
  apply h.2.2
  simp [Params.α,hz]
namespace copy.FourCycles
theorem Params.vary_eventually (p : Params) (ha : admissible p) :
    ∀ᶠ ab in 𝓝 0, admissible (p.vary ab) := by
  have hA : ContinuousAt (fun u => (p.vary u).A) 0 := by unfold Params.vary; fun_prop
  have hp := ha.1
  have hh : 0 < 1+2*p.q := by linarith only [ha.2.1.1]
  have h₀ : 0 < (p.vary 0).A := by rw [Params.vary_zero]; exact ha.1
  have hy : ContinuousAt (fun u => (p.vary u).xNull (p.vary u).A) 0 :=
    hA.neg.div (continuousAt_const.mul hA) (mul_pos hh h₀).ne'
  have hr : ContinuousAt (fun u => (p.vary u).α) 0 := by
    have he : ContinuousAt (fun u => (p.vary u).e) 0 := by unfold Params.vary; fun_prop
    have hj : ContinuousAt (fun u => (p.vary u).j) 0 := by unfold Params.vary; fun_prop
    have hv : ContinuousAt (fun u => (p.vary u).R (p.vary u).A) 0 := by
      have hq : ContinuousAt (fun u => (p.vary u).q) 0 := continuousAt_const
      have hc : ContinuousAt (fun u => (p.vary u).C) 0 := continuousAt_const
      unfold Params.R
      fun_prop
    exact hv.neg.div (continuousAt_const.add hA) (by positivity)
  have h₁ : (p.vary 0).α ≠ 0 := by rw [Params.vary_zero]; exact ha.2.2
  filter_upwards [continuousAt_const.eventually_lt hA h₀,
    hr.eventually_ne h₁] with u hu hv
  exact ⟨hu,ha.2.1,hv⟩

namespace Variation
variable {p : Params}

theorem Exterior.saddleRange (h : admissible p) : p.saddleRange := ChamberInterior.saddleRange (interior h)
theorem Trajectory.horizontal_pos (h : Trajectory p) (hp : admissible p) (hw : h.w h.T = 1) :
    0 < h.horizontal := by
  apply h.horizontal_pos_general ⟨hp.1,hp.2.1.1⟩ _ hw
  by_contra! he
  have hr (s : ℝ) (hs : s ∈ Ioo 0 h.T) : h.Q s = 0 := by
    apply (h.y_rate _ (Ioo_subset_Icc_self hs)).unique
    refine (hasDerivAt_const s p.A).congr_of_eventuallyEq ?_
    exact (show ∀ᶠ t in 𝓝 s,t ∈ Ioo 0 h.T from isOpen_Ioo.mem_nhds hs).mono
      (fun t ht => he t (Ioo_subset_Icc_self ht))
  have hz (s : ℝ) (hs : s ∈ Ioo 0 h.T) : h.z s = (p.xNull p.A,p.A) := by
    have hh := hr s hs
    have hy : (h.z s).2 = p.A := he s (Ioo_subset_Icc_self hs)
    refine Prod.ext ?_ hy
    simp only [Trajectory.Q,p.field_eval,hy] at hh
    rw [p.xNull_eq,eq_div_iff hp.1.ne']
    simp only [Params.t,div_eq_mul_inv] at *
    linarith
  obtain ⟨t,ht,hu⟩ := exists_between h.pos
  have hv := (h.solution t ⟨ht.le,hu.le⟩).unique ((hasDerivAt_const t (p.xNull p.A,p.A)).congr_of_eventuallyEq
    ((show ∀ᶠ s in 𝓝 t,s ∈ Ioo 0 h.T from Ioo_mem_nhds ht hu).mono hz))
  rw [hz t ⟨ht,hu⟩,p.field_nullcline hp.1.ne'] at hv
  have hw' : p.R p.A = 0 := congrArg Prod.fst hv
  have hk := coeff_ne hp
  simp [κ,hw'] at hk

end Variation
end copy.FourCycles
end

open Lean

private def intended (n : Name) : Name :=
  if n == `FourCycles.Params.admissible then `ChamberClock.admissible
  else if n == `FourCycles.Params.angular then `ChamberClock.angular
  else if n == `FourCycles.Params.strict then `ChamberClock.strict
  else if n.toString.endsWith ".congr_simp" || n.toString.endsWith ".eq_1" then
    `ChamberClock.copy ++ n ++ `raw
  else `ChamberClock.copy ++ n

private def replacement (env : Environment) (n : Name) : Name :=
  let plain := privateToUserName n
  if env.contains (intended n) then intended n
  else if plain != n && env.contains (intended plain) then intended plain
  else n

private partial def rewriteTerms (x : Expr) (env : Environment) : Expr :=
  x.replace fun y => do
    if let .letE _ _ v b _ := y then
      if v.isAppOf `FourCycles.Variation.coefficient_pos then
        return rewriteTerms (b.instantiate1 v) env
    if y.isAppOfArity `ne_of_gt 5 || y.isAppOfArity `LT.lt.ne' 5 then
      let v := y.appArg!
      if v.isAppOfArity `FourCycles.Variation.coefficient_pos 2 then
        return mkAppN (.const `ChamberClock.coeff_ne []) (v.getAppArgs.map (rewriteTerms · env))
    if y.isAppOfArity `And 2 then
      let b := y.appFn!.appArg!
      if b.isAppOfArity `LT.lt 4 && b.appFn!.appArg!.isAppOf `FourCycles.Params.q &&
          b.appArg!.isAppOf `HDiv.hDiv && y.appArg!.isAppOf `And then
        return mkApp b.appFn! (.const `ChamberClock.upper [])
    match y with
    | .const n lvls =>
      let name := replacement env n
      if name != n then some (.const name lvls) else none
    | .proj n i e =>
      let name := replacement env n
      if name != n then some (.proj name i (rewriteTerms e env)) else none
    | _ => none

private partial def adaptOne (n : Name) : StateT NameSet CoreM Unit := do
  if n == `FourCycles.Variation.coefficient_pos then return ()
  if !(`FourCycles.Variation).isPrefixOf (privateToUserName n) then return ()
  if (← get).contains n then return ()
  modify (·.insert n)
  let env ← getEnv
  if replacement env n != n then return ()
  let some d := env.find? n | throwError "missing declaration {n}"
  let some body := d.value? true | return ()
  for k in d.type.getUsedConstants do adaptOne k
  if d.isTheorem && rewriteTerms d.type (← getEnv) == d.type then return ()
  for k in body.getUsedConstants do adaptOne k
  let env ← getEnv
  let type := rewriteTerms d.type env
  let value := rewriteTerms body env
  if type == d.type && value == body then return ()
  let name := intended n
  try
    match d with
    | .thmInfo w => addDecl (.thmDecl {w with name, type, value})
    | .defnInfo w =>
      addDecl (.defnDecl {w with name, type, value})
      setEnv (← (← getEnv).enableRealizationsForConst (← getOptions) name)
    | _ => throwError "expected theorem or definition {n}"
  catch err => throwError "at {n}, {err.toMessageData}"

private def adapt (ns : List Name) : CoreM Unit := do
  let go := ns.forM fun n => adaptOne (`FourCycles.Variation ++ n)
  discard <| go.run {}

set_option maxHeartbeats 10000000 in
run_cmd Lean.Elab.Command.liftCoreM (adapt [`Passages.nested,
    `Passages.constants,
    `Passages.neutral,
    `Passages.mid,
    `Ascending.lap,
    `Ascending.order_at,
    `Regular.neutral,
    `Regular.branch,
    `Regular.outward,
    `Germ.Window.Crossing.orientation,
    `Regular.slope])
noncomputable section
open Set Filter FourCycles.Variation FourCycles.Restoration
open scoped Topology
variable {p : Params} {D : Family} {x : ℝ}
variable {v : Germ p D x} {L : Loop p.field} {w : Germ.Window v L}

private theorem passage (hoff : v.start.2 ≠ p.A) (hp : admissible p) (hT : L.T = v.T) (he : L.z 0 = v.start) :
    (∀ t, 0 < (L.z t).2) ∧ ∃ s ∈ Ioo 0 v.T, (L.z s).2 = p.A ∧ 0 < (p.field.eval (L.z s)).2 := by
  obtain ⟨d⟩ := Saddle.arcs_of_positive (ChamberClock.copy.FourCycles.Variation.Exterior.saddleRange hp) L
    ⟨0,by rw [he]; exact v.upper⟩
  have hh : p.A ∈ Icc (d.y d.a) (d.y d.b) := ⟨d.middle.1.le,d.middle.2.le⟩
  obtain ⟨u,hu,h₁⟩ := intermediate_value_Icc d.ab.le d.y_cont.continuousOn hh
  have h₂ : u ∈ Ioo d.a d.b :=
    ⟨hu.1.lt_of_ne (fun eq => d.middle.1.ne ((congrArg d.y eq).trans h₁)),
      hu.2.lt_of_ne (fun eq => d.middle.2.ne' ((congrArg d.y eq.symm).trans h₁))⟩
  have hz : L.z u ∈ L.z '' Icc 0 L.T := by
    have h := L.per.image_Icc L.pos 0
    rw [zero_add] at h
    rw [h]
    exact mem_range_self _
  obtain ⟨s,hs,h₃⟩ := hz
  have h₄ : (L.z s).2 = p.A := by rw [h₃]; exact h₁
  have hn : L.z s ≠ L.z 0 := by intro e; rw [e,he] at h₄; exact hoff h₄
  have h₅ : s ∈ Ioo 0 L.T :=
    ⟨hs.1.lt_of_ne (fun e => hn (by rw [←e])),
      hs.2.lt_of_ne (fun e => hn (by rw [e]; simpa using L.per 0))⟩
  exact ⟨d.pos,s,hT ▸ h₅,h₄,by rw [h₃]; exact d.rising _ h₂⟩

theorem crossing (w : Germ.Window v L) (hoff : v.start.2 ≠ p.A) (hp : admissible p) :
    Nonempty (Germ.Window.Crossing w) := by
  obtain ⟨_,s,hs,h₁,h₂⟩ := passage hoff hp w.period w.begins
  have ht : s ∈ Icc 0 (3*v.T) := ⟨hs.1.le,by linarith [hs.1,hs.2]⟩
  let u := point x 0
  let f := fun z : Input × ℝ => (w.flow (z.2,z.1)).2
  have hf : ContDiffAt ℝ 2 f (u,s) :=
    ((w.smooth _ ht).comp (u,s) (contDiffAt_snd.prodMk contDiffAt_fst)).snd
  have h₀ : f (u,s) = p.A := by simp only [f,u,w.agrees _ ht,h₁]
  have hd : HasDerivAt (fun t => f (u,t)) (fderiv ℝ f (u,s) (0,1)) s :=
    (hf.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s u).prodMk (hasDerivAt_id s))
  have hu := w.ode.self_of_nhds.2 _ (w.in_range ht)
  rw [show p.vary (point x 0).2 = p from p.vary_zero,w.agrees _ ht] at hu
  have hv := (hasFDerivAt_snd (𝕜 := ℝ) (p := w.flow (s,u))).comp_hasDerivAt s hu
  have hn : fderiv ℝ f (u,s) (0,1) ≠ 0 := (hd.unique hv).symm ▸ h₂.ne'
  have hi : (fderiv ℝ f (u,s) ∘L .inr ℝ Input ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hn),?_⟩
    ext
    simp
  have hr : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  refine ⟨⟨s,hs.1,hs.2,h₂,hf.implicitFunction hr hi,hf.implicitFunction_apply_self hr hi,
    hf.contDiffAt_implicitFunction hr hi,?_⟩⟩
  exact (hf.eventually_apply_implicitFunction hr hi).mono (fun _ h => h.trans h₀)

theorem copy.FourCycles.Variation.Germ.Window.Crossing.regular
    (c : Germ.Window.Crossing w) (hp : admissible p) : Regular c.maps p D (point x 0) := by
  have hc (t : ℝ) : ContDiffAt ℝ 2 (fun u : ℝ × Input => (u.1+c.τ u.2,u.2)) (t,point x 0) :=
    (contDiffAt_fst.add (c.smooth.comp (t,point x 0) contDiffAt_snd)).prodMk contDiffAt_snd
  refine ⟨by rw [c.time]; exact v.pos,c.chart,c.dtime,v.disp,?_,c.returns,ChamberClock.copy.FourCycles.Variation.Germ.Window.Crossing.orientation c hp,?_,?_,?_⟩
  · exact Eventually.of_forall (fun u => by simp [Germ.Window.Crossing.maps])
  · intro t ht
    rw [c.time] at ht
    rw [c.run ht]
    obtain ⟨d⟩ := Saddle.arcs_of_positive (ChamberClock.copy.FourCycles.Variation.Exterior.saddleRange hp) L
      ⟨0,by rw [w.begins]; exact v.upper⟩
    exact d.pos _
  · intro t ht
    rw [c.time] at ht
    have hh := w.smooth _ (c.add_mem ht)
    rw [←c.time_eq] at hh
    exact hh.comp (f := fun u : ℝ × Input => (u.1+c.τ u.2,u.2)) _ (hc _)
  · intro t ht
    rw [c.time] at ht
    have h₁ := (continuous_snd.tendsto (t,point x 0)).eventually w.ode
    have h₂ : t+c.τ (point x 0) ∈ Ioo (-w.δ) (3*v.T+w.δ) := by rw [c.time_eq]; exact w.in_range (c.add_mem ht)
    have h₃ := (hc t).continuousAt.fst.eventually (isOpen_Ioo.mem_nhds h₂)
    filter_upwards [h₁,h₃] with u hu hv
    exact (hu.2 _ hv).comp_add_const u.1 (c.τ u.2)

set_option maxHeartbeats 3000000 in
run_cmd Lean.Elab.Command.liftCoreM (adapt [`Germ.Window.Crossing.original])
private theorem off_mark {m : Plane} (hp : admissible p) (hm : p.field.eval m = 0) :
    m.2 ≠ p.A := by
  intro e
  have hh := congrArg Prod.snd hm
  rw [p.field_eval] at hh
  change m.1 * m.2 + p.A/(1+2*p.q) = 0 at hh
  have hx : m.1 = p.xNull p.A := by
    rw [p.xNull_eq,eq_div_iff hp.1.ne']
    simp only [e,Params.t,div_eq_mul_inv] at *
    linarith
  have hz : m = (p.xNull p.A,p.A) := Prod.ext hx e
  rw [hz,p.field_nullcline hp.1.ne'] at hm
  have hr : p.R p.A = 0 := congrArg Prod.fst hm
  have hh := coeff_ne hp
  simp [κ,hr] at hh


theorem section_data {a : Plane → Plane} (hp : admissible p) (ha : AnalyticAt ℝ a 0) (hy : 0 < (a 0).2)
    (hs : p.field.eval (a 0) = 0) (h : Confinement.HasRay p.field (a 0) x)
    (hz : slice (ray p a) 0 x = 0) :
    ∃ (u : OnSection p (ray p a) x) (s : ℝ), s ∈ Icc 0 u.path.T ∧ u.path.z s = launch (a 0) x := by
  obtain ⟨g,hg⟩ := ray_germ_at ha hy hs h hz
  have hoff : g.start.2 ≠ p.A := by rw [hg]; simpa [launch] using off_mark hp hs
  obtain ⟨L,hT,he⟩ := g.loop
  obtain ⟨w⟩ := g.window hT he
  obtain ⟨c⟩ := crossing w hoff hp
  let u := copy.FourCycles.Variation.Germ.Window.Crossing.onSection c hp
  obtain ⟨s,hs,he⟩ := copy.FourCycles.Variation.Germ.Window.Crossing.original c hp
  exact ⟨u,s,hs,he.trans hg⟩
end

end ChamberClock

namespace ChamberClock
open Set Filter FourCycles FourCycles.Variation FourCycles.Restoration MeasureTheory
open scoped Topology
noncomputable section
variable {p : Params} {b d f x t s : ℝ}
variable {h : Trajectory (shift p b)} {k : Trajectory (shift p d)}

def mass (i : ℝ) {P : Params} (v : Trajectory P) := ∫ t in 0..v.T, v.w t * v.y t^i * v.Q t
def moment (i : ℝ) {P : Params} (v : Trajectory P) := v.numerator / mass i v

theorem zero_moment {P : Params} (v : Trajectory P) : moment 0 v = v.S := by
  simp [moment,mass,Trajectory.S,Trajectory.horizontal]

theorem mass_cont {P : Params} (v : Trajectory P) (i : ℝ) :
    ContinuousOn (fun t => v.w t * v.y t^i * v.Q t) (Icc 0 v.T) := by
  intro t ht
  have hy := (v.y_rate _ ht).continuousAt
  have hQ := (Retention.field_rate P.field (v.solution _ ht)).continuousAt.snd
  have hi := (Real.hasDerivAt_rpow_const (p:=i) (.inl (v.upper _ ht).ne')).continuousAt.comp (f := v.y) hy
  exact (((v.weight t ht).continuousAt.mul hi).mul hQ).continuousWithinAt

abbrev wings (u : Passages h t) (hp : admissible (shift p b)) :=
  copy.FourCycles.Variation.Passages.wings u hp

theorem pressure_eq (u : Passages h t) (hp : admissible (shift p b)) (i : ℝ) :
    pressure i (wings u hp) = moment i h := by
  let E := (wings u hp).e
  let I := (wings u hp).i
  have join (g : ℝ → ℝ) (hc : ContinuousOn g (Icc 0 h.T)) :
      (∫ x in 0..t, g x) + (∫ x in t..h.T, g x) = ∫ x in 0..h.T, g x := by
    apply intervalIntegral.integral_add_adjacent_intervals <;> apply ContinuousOn.intervalIntegrable
    · rw [uIcc_of_le u.cross.1.le]
      exact hc.mono (Icc_subset_Icc_right u.cross.2.le)
    · rw [uIcc_of_le u.cross.2.le]
      exact hc.mono (Icc_subset_Icc_left u.cross.1.le)
  have he := E.span_pos.ne'
  have hi := I.span_pos.ne'
  have ee (a b : ℝ) : a/E.span + (I.span/E.span)*(b/I.span) = (a+b)/E.span := by field_simp
  have en : num E + I.span/E.span*num I = h.numerator/E.span := by
    simp only [num,Score.numvalue,Wing.numerator,ee]
    exact congrArg (fun x => x/E.span) (join _ h.continuous_num)
  have ed : den i E + I.span/E.span*den i I = mass i h/E.span := by
    simp only [den,Score.denvalue,ee]
    exact congrArg (fun x => x/E.span) (join _ (mass_cont h i))
  change (num E+I.span/E.span*num I)/(den i E+I.span/E.span*den i I) = _
  rw [en,ed,div_div_div_cancel_right₀ he]
  rfl

theorem dip (u : Passages h t) (hp : admissible (shift p b)) (a : Ascending h) :
    Nonempty (Dip (wings u hp).i) := by
  obtain ⟨v⟩ := copy.FourCycles.Variation.Ascending.lap a hp
  have e : t = v.crossing := by
    rcases lt_trichotomy t v.crossing with h'|h'|h'
    · exact ((v.passages.above _ ⟨u.cross.1,h'⟩).ne' u.hits).elim
    · exact h'
    · exact ((v.passages.below _ ⟨h',u.cross.2⟩).ne u.hits).elim
  have hv : t ∈ Ioo v.e v.i := e ▸ v.crosses
  exact ⟨⟨v.i,⟨hv.2,v.ilt⟩,fun _ hs => v.fall _ ⟨hv.1.trans hs.1,hs.2⟩,
    fun _ hs => v.back _ ⟨hs.1,hs.2.le⟩,v.turn_i⟩⟩

theorem enclosed (u : Passages h t) (v : Passages k s) (hp : admissible (shift p b))
    (hq : admissible (shift p d)) (a : Ascending h) (a' : Ascending k) (w : Turns k s)
    (hf : Faster h k) (he : (wings v hq).e.c ≤ (wings u hp).e.c) (hi : (wings v hq).i.c ≤ (wings u hp).i.c) :
    Enclosed (wings u hp) (wings v hq) := by
  refine ⟨copy.FourCycles.Variation.Passages.nested u v hp hq w hf he hi,?_,dip u hp a,dip v hq a'⟩
  exact fun x hx y hy hh => hf x ((Icc_subset_Icc_left u.cross.1.le) hx) y ((Icc_subset_Icc_left v.cross.1.le) hy) hh

theorem neutral_order {h k : Trajectory (shift p 0)} (hp : admissible p)
    (ha : p.admissible ∨ ChamberInterior.cap p) (u : Ascending h) (v : Ascending k)
    (hu : h.w h.T = 1) (hv : k.w k.T = 1) (he : h.x 0 < k.x 0) {i : ℝ} (hi : i ∈ Icc 0 1) :
    moment i k < moment i h := by
  have h₀ : admissible (shift p 0) := by simpa using hp
  obtain ⟨a⟩ := copy.FourCycles.Variation.Ascending.lap u h₀
  obtain ⟨b⟩ := copy.FourCycles.Variation.Ascending.lap v h₀
  have hw : k.w b.crossing ≤ h.w a.crossing := by
    rcases ha with h'|h'
    · exact (a.passages.same_order b.passages h' he).le
    · exact (ChamberInterior.Flight.same_order a.passages b.passages (interior hp) h' hu hv he).le
  let i₁ := wings a.passages h₀
  let i₂ := wings b.passages h₀
  have hs : i₂.e.c ≤ i₁.e.c := by
    rw [(copy.FourCycles.Variation.Passages.constants a.passages h₀).2.1,
        (copy.FourCycles.Variation.Passages.constants b.passages h₀).2.1]
    rw [div_le_div_iff₀ (sub_pos.mpr (copy.FourCycles.Variation.Passages.mid b.passages h₀).1)
      (sub_pos.mpr (copy.FourCycles.Variation.Passages.mid a.passages h₀).1)]
    linarith only [hw]
  have h₁ := copy.FourCycles.Variation.Passages.neutral a.passages h₀ hu
  have h₂ := copy.FourCycles.Variation.Passages.neutral b.passages h₀ hv
  have ht : i₂.i.c ≤ i₁.i.c := by rwa [h₁.2,h₂.2]
  have hc := enclosed a.passages b.passages h₀ h₀ u v b.turns (a.same_faster b he) hs ht
  rw [←pressure_eq a.passages h₀,←pressure_eq b.passages h₀]
  exact hc.strict ⟨hp.1,hp.2.1.1⟩ hi h₁.1 h₂.1
end
end ChamberClock

namespace ChamberClock
open FourCycles FourCycles.Variation FourCycles.Restoration Set Filter MeasureTheory
open scoped Topology
noncomputable section
private lemma grows {f : ℝ → ℝ} {x d : ℝ} (df : HasDerivAt f d x) (hd : 0 < d) :
    ∀ᶠ y in 𝓝[>] x, f x < f y := by
  have ht := eventually_nhdsWithin_sign_eq_of_deriv_pos (f := fun y => f y-f x)
    ((df.sub_const (f x)).deriv.symm ▸ hd) (by simp)
  filter_upwards [ht.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hy'
  rw [sign_pos (sub_pos.mpr (show x < y from hy')),sign_eq_one_iff] at hy
  exact sub_pos.mp hy

private lemma stationary {f w : ℝ → ℝ} {x m : ℝ} (df : HasDerivAt f 0 x) (h : f x = 1)
    (hm : m < 1) :
    HasDerivAt (fun y => 1+(f y-1)/(1-min (w y) m)) 0 x := by
  refine small (K := (1-m)⁻¹) df (Eventually.of_forall ?_)
  intro y
  have hp : 0 < 1-m := sub_pos.mpr hm
  have hl : 1-m ≤ 1-min (w y) m := sub_le_sub_left (min_le_right _ _) _
  simp only [h,sub_self,zero_div,add_zero,add_sub_cancel_left,abs_div,abs_of_pos (hp.trans_le hl)]
  rw [inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hp hl

variable {p : Params} {k : Trajectory (shift p 0)} {x t : ℝ}

theorem falling_under {z g : ℝ} (hz : z ∈ Icc 0 1) (u : Passages k t) (hk : Ascending k)
    (hp : admissible p) (hu : k.w k.T = 1)
    {S w f W : ℝ → ℝ} (dW : HasDerivAt W g x) (hg : g < 0)
    (df : HasDerivAt f 0 x) (hS : S x = moment z k) (hW : W x = k.w t) (he : f x = 1)
    (compares : ∀ᶠ y in 𝓝[>] x, ∃ (b : ℝ) (h : Trajectory (shift p b)) (r : ℝ),
      admissible (shift p b) ∧ Ascending h ∧ Passages h r ∧ Nonempty (Turns h r) ∧ Faster k h ∧
      S y = moment z h ∧ w y = h.w r ∧ f y = h.w h.T ∧ w y ≤ W y) : Falls S x := by
  have h₀ : admissible (shift p 0) := by simpa using hp
  let a := wings u h₀
  let m := k.w t
  let c := fun y => W y/(1-W y)
  let l := fun y => 1+(f y-1)/(1-min (w y) m)
  have hm : m < 1 := (copy.FourCycles.Variation.Passages.mid u h₀).1
  have hn : 0 < 1-W x := by rw [hW]; exact sub_pos.mpr hm
  have dc : HasDerivAt c (g/(1-W x)^2) x := by
    convert! dW.div (dW.const_sub 1) hn.ne' using 1
    ring
  have dg : g/(1-W x)^2 < 0 := div_neg_of_neg_of_pos hg (sq_pos_of_pos hn)
  have es : S x = pressure z a := hS.trans (pressure_eq u h₀ z).symm
  have ec : c x = a.e.c := by simp [c,hW,a,(copy.FourCycles.Variation.Passages.constants u h₀).2.1]
  have el : l x = a.balance := by simp [l,he,a,(copy.FourCycles.Variation.Passages.neutral u h₀ hu).1]
  have hl : HasDerivAt l 0 x := stationary df he hm
  have hd := grows ((df.const_mul m).sub dW) (by simpa using neg_pos.mpr hg)
  have hv := grows dW.neg (neg_pos.mpr hg)
  have ebal : a.balance = 1 := (copy.FourCycles.Variation.Passages.neutral u h₀ hu).1
  apply falling_bound ⟨hp.1,hp.2.1.1⟩ hz a dc dg hl ebal es ec (el.trans ebal)
  filter_upwards [compares,hd,hv] with y hy hd hv
  obtain ⟨b,h,r,hb,hk',v,⟨ht⟩,hf,hS,hw,hf',hWY⟩ := hy
  have hh : W y < m := by simpa [hW] using hv
  have hi : W y < m*f y := by
    change m*f x - W x < m*f y-W y at hd
    rw [he,hW] at hd
    dsimp only [m] at hd ⊢
    linarith
  have hn' : 0 < 1-W y := sub_pos.mpr (hh.trans hm)
  have hw' : w y < m := hWY.trans_lt hh
  obtain ⟨e,b₁,b₂⟩ := copy.FourCycles.Variation.Passages.constants v hb
  rw [←hw,←hf'] at e b₂
  rw [←hw] at b₁
  have h₁ : (wings v hb).e.c ≤ c y := by
    rw [b₁]
    apply (div_le_div_iff₀ (sub_pos.mpr (hw'.trans hm)) hn').mpr
    linarith only [hWY]
  have h₂ : c y ≤ c x := by
    apply (div_le_div_iff₀ hn' hn).mpr
    rw [hW]
    dsimp only [m] at hh
    linarith only [hh]
  have h₃ : (wings v hb).i.c ≤ a.i.c := by
    have hj := (copy.FourCycles.Variation.Passages.mid v hb).2
    rw [←hw,←hf'] at hj
    rw [b₂,(copy.FourCycles.Variation.Passages.neutral u h₀ hu).2,←ec]
    apply (div_le_div_iff₀ (sub_pos.mpr hj) hn).mpr
    rw [hW]
    dsimp only [m] at hi
    linarith only [hi,hWY]
  have h₄ : l y = (wings v hb).balance := by
    rw [e]
    unfold l
    rw [min_eq_left hw'.le]
    field_simp [(sub_pos.mpr (hw'.trans hm)).ne']
    ring
  exact ⟨wings v hb,enclosed u v h₀ hb hk hk' ht hf (h₁.trans (ec ▸ h₂)) h₃,
    hS.trans (pressure_eq v hb z).symm,h₁,h₂,h₄⟩


variable {m : Maps} {D : Family} {β : ℝ → ℝ}
namespace Regular
variable (r : Regular m p D (point x 0)) (hz : D (point x 0) = 0)
theorem initial_gain (u : Passages (r.path hz) t) (hp : admissible p)
    (v : Branch D x β) (ht : 0 < (m.tangent (point x 0)).1) :
    ∃ a > 0, ∀ᶠ y in 𝓝[>] x, ∀ (s : Regular m p D (point y (β y))) (hy : D (point y (β y)) = 0),
      (s.path hy).y 0 = p.A →
      a*(y-x) + |β y| * (Saddle.S p p.A / p.A) * ((s.path hy).T+(ChamberInterior.Flight.duration u)) <
        Exterior.speed p ((s.path hy).z 0) - Exterior.speed p ((r.path hz).z 0) := by
  let V := Saddle.S p p.A / p.A
  have hV : 0 < V := div_pos (Saddle.S_pos _ hp.1) hp.1
  let T := fun y => m.time (point y (β y))+(ChamberInterior.Flight.duration u)
  let X := fun y => (m.sec (point y (β y))).1
  let d := (m.tangent (point x 0)).1
  have hsec := (r.chart.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
    x v.velocity (by rw [v.start])
  have dX : HasDerivAt X d x := by
    have hg := (hasFDerivAt_fst (𝕜 := ℝ) (p := m.sec (point x (β x)))).comp_hasDerivAt x hsec
    exact hg
  have dT : DifferentiableAt ℝ T x :=
    ((r.dtime.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq
      x v.velocity (by rw [v.start])).differentiableAt.add_const (ChamberInterior.Flight.duration u)
  have dB : HasDerivAt (fun y => |β y|) 0 x := by
    apply small (K := 1) v.deriv
    simp [v.start]
  let a := V*d/2
  have ha : 0 < a := half_pos (mul_pos hV ht)
  let f := fun y => V*X y - |β y| *V*T y - a*(y-x)
  have df : HasDerivAt f a x := by
    convert! ((dX.const_mul V).sub ((dB.mul_const V).mul dT.hasDerivAt)).sub
      (((hasDerivAt_id x).sub_const x).const_mul a) using 1
    simp only [v.start,abs_zero,zero_mul,zero_add,sub_zero,mul_one]
    unfold a
    ring
  refine ⟨a,ha,?_⟩
  filter_upwards [grows df ha] with y hy s hr he
  rw [Exterior.speed_at p _ he,Exterior.speed_at p _ u.starts,r.start_eq hz,
    show (s.path hr).z 0 = m.sec (point y (β y)) from s.start.self_of_nhds]
  change a*(y-x) + |β y| * V * T y < V*(X y+p.t) - V*(_+p.t)
  simp only [f,X,v.start,abs_zero,zero_mul,sub_self,mul_zero,sub_zero] at hy
  unfold X
  linarith only [hy]

end Regular


def signal (m : Maps) (p : Params) (i : ℝ) (u : Input) :=
  (∫ t in 0..m.time u, m.weight p u t * (m.run u t).2 * (1+(m.run u t).2)) /
  (∫ t in 0..m.time u, m.weight p u t * (m.run u t).2^i * ((p.vary u.2).field.eval (m.run u t)).2)

theorem signal_eq {x b i : ℝ} (w : Regular m p D (point x b)) (hz : D (point x b) = 0) :
    signal m p i (point x b) = moment i (w.path hz) := by
  unfold signal
  rw [show p.vary (point x b).2 = shift p b from vary_shift p b]
  rfl

theorem signal_zero (m : Maps) (p : Params) : signal m p 0 = m.S p := by
  funext u
  simp [signal,Maps.S]

theorem orbit_falls (hp : admissible p) (hc : p.admissible ∨ ChamberInterior.cap p)
    (r : Regular m p D (point x 0)) {hz : D (point x 0) = 0} (hu : Ascending (r.path hz))
    (v : Branch D x β) (hsec : ∀ᶠ y in 𝓝 x, (m.sec (point y (β y))).2 = p.A)
    (hd : deriv (slice D 0) x = 0) (h₂ : iteratedDeriv 2 (slice D 0) x = 0)
    {i : ℝ} (hi : i ∈ Icc 0 1) : Falls (fun y => signal m p i (point y (β y))) x := by
  classical
  obtain ⟨τ,u⟩ := copy.FourCycles.Variation.Regular.outward r v hp hu hsec
  have e : Regular m p D (x,0) := r
  have df := e.final_rate v hd h₂
  have hm := r.final_neutral hz hd
  obtain ⟨B,hB,hbound⟩ := r.speed_bound
  obtain ⟨a,ha,hgain⟩ := Regular.initial_gain r hz u.base hp v u.tangent
  let h := r.path hz
  let T := ChamberInterior.Flight.duration u.base
  have ht : 0 < T := ChamberInterior.Flight.duration_pos u.base (interior hp)
  have eT : T = u.base.duration := by simp [T,ChamberInterior.Flight.duration,Passages.duration,hm]
  let W := fun y => h.w (τ x) / (1 + a*(y-x)*T/B)
  let w := fun y => m.weight p (point y (β y)) (τ y)
  let F := fun y => m.finalWeight p (point y (β y))
  let G := if p.admissible then W else F*W
  have hs : F x = 1 := by unfold F;rw [v.start];exact hm
  have hw := h.positive _ (Ioo_subset_Icc_self u.base.cross)
  have dW : HasDerivAt W (-(h.w (τ x)*(a*T/B))) x := by
    have dh := (((((hasDerivAt_id x).sub_const x).const_mul a).mul_const T).div_const B).const_add 1
    have hh := (hasDerivAt_const x (h.w (τ x))).div dh (by simp)
    simpa only [id_eq,sub_self,mul_zero,zero_mul,zero_div,add_zero,one_pow,mul_one,
      zero_sub,div_one] using! hh
  have dF : HasDerivAt F 0 x := df
  have dG : HasDerivAt G (-(h.w (τ x)*(a*T/B))) x := by
    unfold G
    split_ifs
    · exact dW
    simpa only [zero_mul,zero_add,hs,one_mul] using! dF.mul dW
  have hg : G x = (r.path hz).w (τ x) := by unfold G;split_ifs <;> simp [W,h,hs]
  have hn := neg_neg_of_pos (mul_pos hw (div_pos (mul_pos ha ht) hB))
  refine falling_under (w := w) hi u.base hu hp hm dG hn dF ?_ hg hs ?_
  · rw [v.start,signal_eq r hz]
  have hv := v.at_zero.mono_left (nhdsWithin_le_nhds (s := Ioi x))
  have hv' := (continuous_snd.tendsto (point x 0)).comp hv
  have hp' := hv'.eventually (copy.FourCycles.Params.vary_eventually p hp)
  have ha' : ∀ᶠ y in 𝓝[>] x, p.admissible → (shift p (β y)).admissible := by
    by_cases he : p.admissible
    · filter_upwards [hv'.eventually (p.vary_eventually he)] with y hy _
      change (p.vary (0,β y)).admissible at hy
      rwa [vary_shift] at hy
    exact Eventually.of_forall (fun _ h' => (he h').elim)
  filter_upwards [hv.eventually r.eventually,v.roots.filter_mono nhdsWithin_le_nhds,hp',ha',u.nested,
    hv.eventually hbound,hgain,self_mem_nhdsWithin,r.starts_outward v hu hsec] with y k he hb hb' hk hbound hgain hxy hk'
  obtain ⟨hs,hc',hf⟩ := hk k he
  change admissible (p.vary (0,β y)) at hb
  rw [vary_shift] at hb
  refine ⟨β y,k.path he,τ y,hb,(hk' k he).1,hs,hc',hf,signal_eq k he,rfl,rfl,?_⟩
  have heq := hgain k he hs.starts
  unfold G
  split_ifs with he'
  · have hm' : 0 ≤ |β y| * (Saddle.S p p.A / p.A) := mul_nonneg (abs_nonneg _) (div_pos (Saddle.S_pos _ hp.1) hp.1).le
    have hv' := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (a := (k.path he).T) ht.le) hm'
    unfold W
    rw [eT]
    exact hs.quantitative he' (hb' he') u.base (mul_pos ha (sub_pos.mpr hxy)) hB
      ((add_le_add_right hv' _).trans_lt heq) hbound
  have test := ChamberInterior.Flight.quantitative hs (interior hp) u.base (hc.resolve_left he')
    hm (mul_pos ha (sub_pos.mpr hxy)) hB heq hbound
  rw [mul_div_assoc] at test
  exact test

end
end ChamberClock

namespace ChamberClock
open Set Filter FourCycles FourCycles.Variation FourCycles.Restoration MeasureTheory
open scoped Topology

-- A local name for the unchanged differentiable-integral theorem.
open Lean in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let some w := env.find? `FourCycles.Quarter.Joint.smooth | throwError "missing theorem"
  let some a := w.value? true | throwError "missing proof"
  let some n := a.getUsedConstants.find? (·.toString.endsWith ".Joint.integral_rate")
     | throwError "missing integral theorem"
  let some (.thmInfo d) := env.find? n | throwError "missing declaration"
  addDecl (.thmDecl {d with name := `ChamberClock.integral_rate, value := mkConst n (d.levelParams.map Level.param)})

noncomputable section
variable {p : Params} {m : Maps} {D : Family} {u : Input}

private def coord (m : Maps) (z : Input × ℝ) := (m.time z.1 * z.2, z.1)
private def full (m : Maps) (p : Params) (z : Input × ℝ) :=
  (p.vary z.1.2).field.eval (m.z (coord m z))
private def cross (m : Maps) (p : Params) (z : Input × ℝ) :=
  wedge (full m p z) (fderiv ℝ m.z (coord m z) (0,radial))
private def ordinate (m : Maps) (z : Input × ℝ) := (m.z (coord m z)).2

private theorem smooth_parts (r : Regular m p D u) (s : ℝ) (hs : s ∈ Icc 0 1) :
    ContDiffAt ℝ 1 (ordinate m) (u,s) ∧ ContDiffAt ℝ 1 (full m p) (u,s) ∧
      ContDiffAt ℝ 1 (cross m p) (u,s) ∧ 0 < ordinate m (u,s) ∧ cross m p (u,s) ≠ 0 := by
  have hu := r.period_pos
  have ht : m.time u*s ∈ Icc 0 (m.time u) :=
    ⟨mul_nonneg hu.le hs.1,mul_le_of_le_one_right hu.le hs.2⟩
  have hc : ContDiffAt ℝ 1 (coord m) (u,s) :=
    ((r.dtime.comp (u,s) contDiffAt_fst).mul contDiffAt_snd).prodMk contDiffAt_fst
  have hz : ContDiffAt ℝ 2 m.z (coord m (u,s)) := r.smooth _ ht
  have ht' : ContDiffAt ℝ 1 (fun z => m.z (coord m z)) (u,s) :=
    (hz.of_le (by norm_num)).comp (u,s) hc
  have hv : ContDiffAt ℝ 1 (full m p) (u,s) := by
    unfold full
    simp only [Params.field_eval,Params.vary]
    fun_prop
  have hd : ContDiffAt ℝ 1 (fun z => fderiv ℝ m.z (coord m z) (0,radial)) (u,s) :=
    ((hz.fderiv_right (m := 1) (by norm_num)).comp (u,s) hc).clm_apply contDiffAt_const
  have hw : ContDiffAt ℝ 1 (cross m p) (u,s) :=
    (hv.fst.mul hd.snd).sub (hv.snd.mul hd.fst)
  have hne : m.weight p u (m.time u*s)*cross m p (u,s) = -m.normal p u := r.homogeneous _ ht
  exact ⟨ht'.snd,hv,hw,r.upper _ ht,right_ne_zero_of_mul (hne.symm ▸ neg_ne_zero.mpr r.orientation.ne')⟩

private def front (m : Maps) (p : Params) (z : Input × ℝ) :=
  ordinate m z * (1+ordinate m z) / cross m p z
private def back (m : Maps) (p : Params) (i : ℝ) (z : Input × ℝ) :=
  (ordinate m z)^i * (full m p z).2 / cross m p z

private theorem integral_eq (r : Regular m p D u) (g : ℝ → ℝ) :
    (∫ t in 0..m.time u, m.weight p u t * g t) =
      -m.normal p u * m.time u * (∫ s in (0:ℝ)..1, g (m.time u*s) / cross m p (u,s)) := by
  have e := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (fun t => m.weight p u t*g t) (m.time u)
  simp only [mul_zero,mul_one,smul_eq_mul] at e
  rw [←e,mul_comm (-m.normal p u) (m.time u),mul_assoc]
  congr 1
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro s hs
  have ht : m.time u*s ∈ Icc 0 (m.time u) :=
    ⟨mul_nonneg r.period_pos.le hs.1,mul_le_of_le_one_right r.period_pos.le hs.2⟩
  have he : m.weight p u (m.time u*s)*cross m p (u,s) = -m.normal p u := r.homogeneous _ ht
  have hn := (smooth_parts r s hs).2.2.2.2
  rw [←he]
  field_simp

private theorem avg_eq (r : Regular m p D u) (i : ℝ) :
    signal m p i u = Quarter.Joint.average (front m p) u/Quarter.Joint.average (back m p i) u := by
  unfold signal
  simp only [mul_assoc]
  rw [integral_eq r,integral_eq r,mul_div_mul_left _ _ (mul_ne_zero (neg_ne_zero.mpr r.orientation.ne') r.period_pos.ne')]
  rfl

theorem signal_diff (r : Regular m p D u) (i : ℝ) (he : 0 < signal m p i u) :
    DifferentiableAt ℝ (signal m p i) u := by
  have h₁ : DifferentiableAt ℝ (Quarter.Joint.average (front m p)) u := by
    refine (integral_rate ?_).differentiableAt
    intro s hs
    obtain ⟨a,b,c,d,e⟩ := smooth_parts r s hs
    exact (a.mul (contDiffAt_const.add a)).div c e
  have h₂ : DifferentiableAt ℝ (Quarter.Joint.average (back m p i)) u := by
    refine (integral_rate ?_).differentiableAt
    intro s hs
    obtain ⟨a,b,c,d,e⟩ := smooth_parts r s hs
    exact ((a.rpow_const_of_ne d.ne').mul b.snd).div c e
  have hz : Quarter.Joint.average (back m p i) u ≠ 0 := by
    intro h
    rw [avg_eq r,h,div_zero] at he
    exact lt_irrefl _ he
  exact (h₁.mul (h₂.inv hz)).congr_of_eventuallyEq (r.eventually.mono (fun _ h => (avg_eq h i).trans (div_eq_mul_inv _ _)))

end
end ChamberClock

namespace ChamberClock
open FourCycles FourCycles.Variation FourCycles.Restoration Set Filter MeasureTheory
open scoped Topology
noncomputable section
variable {p : Params} {a : Plane → Plane} {x y : ℝ}
private theorem cap_of_neutral (hp : ChamberSourceVariation.admissible p) (hreg : 1+4*p.k*p.C < 0 ∨ (p.θ < 0 ∧ 0 ≤ p.β))
    (he : p.field.eval (a 0) = 0) (hy : 0 < (a 0).2) (h : Confinement.HasRay p.field (a 0) x)
    (hz : slice (ray p a) 0 x = 0) (hd : deriv (slice (ray p a) 0) x = 0) :
    ChamberInterior.cap p := by
  have eq : slice (ray p a) 0 = rayReturn p.field (a 0) - id := by
    funext t
    simp [slice,ray,Confinement.delta]
  rw [eq] at hz hd
  have hmul : 1 ≤ deriv (rayReturn p.field (a 0)) x := by
    have hs := (h.regular he).1.differentiableAt.hasDerivAt.sub (hasDerivAt_id x)
    rw [hs.deriv] at hd
    linarith only [hd]
  obtain ⟨Γ,hi,hP⟩ := h.orbit he (sub_eq_zero.mp hz)
  apply ChamberSourceVariation.physical_cap hp hreg _ hP hmul
  obtain ⟨z,hte,hn,⟨T,hT,hper⟩,e⟩ := hP.periodic
  let L : Loop p.field := ⟨z,hte,hn,T,hT,hper⟩
  have hk := (show launch (a 0) x ∈ Γ ∩ markRay (a 0) from hi.symm ▸ mem_singleton _).1
  rw [←e] at hk ⊢
  obtain ⟨s,hs⟩ := hk
  have hpos : 0 < (L.z s).2 := by simpa [L,hs,launch] using hy
  obtain ⟨d⟩ := Saddle.arcs_of_positive (ChamberInterior.saddleRange (ChamberSourceVariation.basic hp)) L ⟨s,hpos⟩
  rintro _ ⟨u,rfl⟩
  exact d.pos u

/-- Strict sinks or strong sources with one direction or with
negative theta and a nonnegative second residue. -/
def domain (p : Params) := p.admissible ∨
  (0 < p.A ∧ 0 < p.q ∧ p.q < 1 ∧ p.α < 0 ∧ (1+4*p.k*p.C < 0 ∨ (p.θ < 0 ∧ 0 ≤ p.β)))

private theorem gate (hp : domain p) (he : p.field.eval (a 0) = 0) (hy : 0 < (a 0).2)
    (h : Confinement.HasRay p.field (a 0) x)
    (hz : slice (ray p a) 0 x = 0) (hd : deriv (slice (ray p a) 0) x = 0) :
    admissible p ∧ (p.admissible ∨ ChamberInterior.cap p) := by
  rcases hp with h'|⟨hA,hq,hk,hα,hreg⟩
  · exact ⟨⟨h'.1,⟨h'.2.1.1,by linarith only [h'.2.1.2.1]⟩,h'.2.2.1.ne'⟩,.inl h'⟩
  exact ⟨⟨hA,⟨hq,hk⟩,hα.ne⟩,.inr (cap_of_neutral ⟨hA,⟨hq,hk⟩,hα⟩ hreg he hy h hz hd)⟩

theorem moment_pos (hp : admissible p) {h : Trajectory (shift p 0)} (h' : Ascending h) (i : ℝ) :
    0 < moment i h := by
  have hp' : admissible (shift p 0) := by simpa using hp
  obtain ⟨k⟩ := copy.FourCycles.Variation.Ascending.lap h' hp'
  rw [←pressure_eq k.passages hp']
  exact pressure_pos ⟨hp.1,hp.2.1.1⟩ _ _

theorem regular_higher {D : Family} (hp : admissible p) (hc : p.admissible ∨ ChamberInterior.cap p)
    (u : OnSection p D x) (hd : deriv (slice D 0) x = 0) (h₂ : iteratedDeriv 2 (slice D 0) x = 0) :
    0 < Db D x ∧ deriv (ratio D) x / κ p < 0 ∧ ∃ β : ℝ → ℝ, Branch D x β ∧
      ∀ i ∈ Icc (0:ℝ) 1, 0 < moment i u.path ∧
        ∃ d < 0, HasDerivAt (fun y => signal u.maps p i (point y (β y))) d x := by
  have r : Regular u.maps p D (x,0) := u.regular
  obtain ⟨β,v⟩ := copy.FourCycles.Variation.Regular.branch r hp u.root hd
  have hsec : ∀ᶠ y in 𝓝 x, (u.maps.sec (point y (β y))).2 = p.A := by
    have hv : Tendsto (fun y => (y,β y)) (𝓝 x) (𝓝 (x,(0:ℝ))) := by
      simpa [v.start] using (continuousAt_id.prodMk v.deriv.continuousAt).tendsto
    exact hv.eventually u.horizontal
  have test (i : ℝ) (hi : i ∈ Icc 0 1) : 0 < moment i u.path ∧
      ∃ d < 0, HasDerivAt (fun y => signal u.maps p i (point y (β y))) d x := by
    have hh := orbit_falls hp hc u.regular u.ascending v hsec hd h₂ hi
    have he := moment_pos hp u.ascending i
    have he' : 0 < signal u.maps p i (point x 0) := by rwa [signal_eq u.regular u.root]
    have ht := signal_diff u.regular i he'
    have ht' : DifferentiableAt ℝ (fun y => signal u.maps p i (point y (β y))) x :=
      (ht.hasFDerivAt.comp_hasDerivAt_of_eq x v.velocity (by rw [v.start])).differentiableAt
    exact ⟨he,_,hh.deriv ht',ht'.hasDerivAt⟩
  obtain ⟨_,d,hn,hy⟩ := test 0 ⟨le_rfl,zero_le_one⟩
  rw [signal_zero] at hy
  have hf := copy.FourCycles.Variation.Regular.slope r v hp hd h₂
  exact ⟨(copy.FourCycles.Variation.Regular.neutral r hp u.root hd).1,(hf.unique hy).symm ▸ hn,β,v,test⟩

/-- Infinitesimal comparison for the unmodified family and both moment denominators.
The integrated signal is evaluated along the periodic branch through the physical ray. -/
theorem ray_higher (hp : domain p) (ha : AnalyticAt ℝ a 0) (hy : 0 < (a 0).2)
    (he : p.field.eval (a 0) = 0) (h : Confinement.HasRay p.field (a 0) x)
    (hz : slice (ray p a) 0 x = 0) (hd : deriv (slice (ray p a) 0) x = 0)
    (h₂ : iteratedDeriv 2 (slice (ray p a) 0) x = 0) :
    0 < Db (ray p a) x ∧ deriv (ratio (ray p a)) x / κ p < 0 ∧
    ∃ (u : OnSection p (ray p a) x) (β : ℝ → ℝ), Branch (ray p a) x β ∧
      (∃ t ∈ Icc 0 u.path.T, u.path.z t = launch (a 0) x) ∧
      ∀ i ∈ Icc (0:ℝ) 1, 0 < moment i u.path ∧
        ∃ d < 0, HasDerivAt (fun y => signal u.maps p i (point y (β y))) d x := by
  obtain ⟨hg,hc⟩ := gate hp he hy h hz hd
  obtain ⟨u,hs⟩ := section_data hg ha hy he h hz
  obtain ⟨h₁,h₂',β,hb,hh⟩ := regular_higher hg hc u hd h₂
  exact ⟨h₁,h₂',u,β,hb,hs,hh⟩

/-- Strict comparison on two physical neutral orbits, with no
regularity or neutral-contact hypothesis between them. -/
theorem ray_order (hp : domain p) (ha : AnalyticAt ℝ a 0) (hy : 0 < (a 0).2)
    (he : p.field.eval (a 0) = 0) (h : Confinement.HasRay p.field (a 0) x)
    (k : Confinement.HasRay p.field (a 0) y)
    (hz : slice (ray p a) 0 x = 0) (hd : deriv (slice (ray p a) 0) x = 0)
    (hz' : slice (ray p a) 0 y = 0) (hd' : deriv (slice (ray p a) 0) y = 0) (hxy : x < y) :
    0 < Db (ray p a) x ∧ 0 < Db (ray p a) y ∧ (ratio (ray p a) y-ratio (ray p a) x)/κ p < 0 ∧
    ∃ (u : OnSection p (ray p a) x) (v : OnSection p (ray p a) y),
      (∃ s ∈ Icc 0 u.path.T, u.path.z s = launch (a 0) x) ∧
      (∃ t ∈ Icc 0 v.path.T, v.path.z t = launch (a 0) y) ∧
      ∀ i ∈ Icc (0:ℝ) 1, 0 < moment i v.path ∧ moment i v.path < moment i u.path := by
  obtain ⟨hg,hc⟩ := gate hp he hy h hz hd
  obtain ⟨u,s,h₁,h₂⟩ := section_data hg ha hy he h hz
  obtain ⟨v,t,h₃,h₄⟩ := section_data hg ha hy he k hz'
  have h₅ : u.path.y s = v.path.y t := by simp [Trajectory.y,h₂,h₄,launch]
  have h₆ : u.path.x s < v.path.x t := by simpa [Trajectory.x,h₂,h₄,launch] using hxy
  have h₇ : 0 < u.path.Q s := by
    rw [Trajectory.Q,h₂,shift_zero]
    exact launch_positive he hy h.pos
  have hh := copy.FourCycles.Variation.Ascending.order_at u.ascending v.ascending hg h₁ h₃ h₅ h₇ h₆
  have test (i : ℝ) (hi : i ∈ Icc 0 1) : 0 < moment i v.path ∧ moment i v.path < moment i u.path :=
    ⟨moment_pos hg v.ascending i,neutral_order hg hc u.ascending v.ascending
      (u.regular.final_neutral u.root hd) (v.regular.final_neutral v.root hd') hh hi⟩
  have r : Regular u.maps p (ray p a) (x,0) := u.regular
  have r' : Regular v.maps p (ray p a) (y,0) := v.regular
  have hm := copy.FourCycles.Variation.Regular.neutral r hg hz hd
  have hn := copy.FourCycles.Variation.Regular.neutral r' hg hz' hd'
  refine ⟨hm.1,hn.1,?_,u,v,⟨s,h₁,h₂⟩,⟨t,h₃,h₄⟩,test⟩
  have hs := (test 0 ⟨le_rfl,zero_le_one⟩).2
  simp only [zero_moment,OnSection.path,v.regular.path_S,u.regular.path_S,point_zero] at hs
  rw [hn.2,hm.2,add_sub_add_left_eq_sub,←mul_sub,mul_div_cancel_left₀ _ (coeff_ne hg)]
  exact sub_neg.mpr hs

end
end ChamberClock
