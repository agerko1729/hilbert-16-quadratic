/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Two wings with matched speeds, possibly infinite clocks at their turns. -/
import AscendFlightTail261
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open Set MeasureTheory
open FourCycles.Excursion (rises nonneg_end)
open ChamberFlightTail (inc)
noncomputable section
namespace TridentTerminal
variable {a b h k ε x : ℝ} {W V : ℝ →ℝ}

structure Leg (h ε : ℝ) (W : ℝ →ℝ) where
  v : ℝ→ℝ
  H : 0 < h
  cont : ContinuousOn v (Icc 0 h)
  pos : ∀ x∈Ico 0 h, 0 < v x
  rest : v h=0
  ode : ∀ x∈Ioo 0 h, HasDerivAt (fun y => v y^2/2) (ε*v x-W x) x

namespace Leg
variable (i : Leg h ε W) (e : Leg k ε V)
theorem nn (hx : x∈Icc 0 h) : 0 ≤ i.v x := by
  rcases hx.2.eq_or_lt with he|he
  · rw [he,i.rest]
  exact (i.pos _ ⟨hx.1,he⟩).le

def ratio (x : ℝ) := 2*ε/(i.v x+e.v x)
def factor (x : ℝ) := Real.exp (-(∫ t in 0..x, ratio i e t))
def gap (x : ℝ) := factor i e x*(i.v x^2/2-e.v x^2/2)

theorem system (hb : 0 < b) (hl : b < h) (hr : b ≤ k) :
    ContinuousOn (gap i e) (Icc 0 b) ∧
    ∀ x∈Ioo 0 b, HasDerivAt (gap i e) (factor i e x*(V x-W x)) x := by
  have ht (x : ℝ) (hx : x∈Icc 0 b) : 0 < i.v x+e.v x :=
    add_pos_of_pos_of_nonneg (i.pos _ ⟨hx.1,hx.2.trans_lt hl⟩) (e.nn ⟨hx.1,hx.2.trans hr⟩)
  have ci := i.cont.mono (Icc_subset_Icc_right hl.le)
  have ce := e.cont.mono (Icc_subset_Icc_right hr)
  have cp : ContinuousOn (ratio i e) (Icc 0 b) := continuousOn_const.div (ci.add ce) (fun _ hu => (ht _ hu).ne')
  have hg : IntervalIntegrable (ratio i e) volume 0 b :=
    (show ContinuousOn (ratio i e) (uIcc 0 b) by rwa [uIcc_of_le hb.le]).intervalIntegrable
  let J := fun x => ∫ t in 0..x, ratio i e t
  have hj : ContinuousOn J (Icc 0 b) := by
    rw [←uIcc_of_le hb.le]
    exact intervalIntegral.continuousOn_primitive_interval' hg left_mem_uIcc
  refine ⟨(Real.continuous_exp.comp_continuousOn hj.neg).mul (((ci.pow 2).div_const 2).sub ((ce.pow 2).div_const 2)),?_⟩
  intro x hx
  have ht' := ht x (Ioo_subset_Icc_self hx)
  have hx' : x ∈ uIcc 0 b := by rw [uIcc_of_le hb.le];exact Ioo_subset_Icc_self hx
  have hv : HasDerivAt J (ratio i e x) x := intervalIntegral.integral_hasDerivAt_right
    (hg.mono_set (uIcc_subset_uIcc_left hx'))
    ((cp.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
    ((cp x (Ioo_subset_Icc_self hx)).continuousAt (Icc_mem_nhds hx.1 hx.2))
  have he := (hv.neg.exp.fun_mul
      ((i.ode _ ⟨hx.1,hx.2.trans hl⟩).fun_sub (e.ode _ ⟨hx.1,hx.2.trans_le hr⟩)))
  refine he.congr_deriv ?_
  change factor i e x*(-ratio i e x)*(i.v x^2/2-e.v x^2/2)+_ = _
  unfold ratio factor
  dsimp only [J,Pi.neg_apply]
  field_simp;ring

theorem beats (hx : x∈Icc 0 h) (hy : x∈Icc 0 k) : 0 < gap i e x ↔ e.v x < i.v x := by
  unfold gap factor
  rw [mul_pos_iff_of_pos_left (Real.exp_pos _),sub_pos,div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2),
      sq_lt_sq₀ (e.nn hy) (i.nn hx)]

theorem after (hx : 0 < x) (hh : x < h) (hk : x ≤ k) (he : i.v 0=e.v 0)
    (hs : ∀ u∈Ioo 0 x, W u < V u) : e.v x < i.v x := by
  obtain ⟨hc,hd⟩ := system i e hx hh hk
  rw [←beats i e ⟨hx.le,hh.le⟩ ⟨hx.le,hk⟩,←show gap i e 0=0 by simp [gap,he]]
  apply rises hx hc
  intro t ht
  rw [(hd _ ht).deriv]
  exact mul_pos (Real.exp_pos _) (sub_pos.mpr (hs _ ht))

theorem before (hx : 0 < x) (hk : x < k) (hh : k < h)
    (hs : ∀ u∈Ioo x k, V u ≤ W u) : e.v x < i.v x := by
  obtain ⟨hc,hd⟩ := system i e e.H hh le_rfl
  have ht : 0 < gap i e k := (beats i e ⟨e.H.le,hh.le⟩ ⟨e.H.le,le_rfl⟩).mpr
    (by rw [e.rest];exact i.pos _ ⟨e.H.le,hh⟩)
  refine (beats i e ⟨hx.le,(hk.trans hh).le⟩ ⟨hx.le,hk.le⟩).mp (ht.trans_le ?_)
  apply neg_le_neg_iff.mp
  apply inc (V := -(gap i e)) hk.le (hc.neg.mono (Icc_subset_Icc_left hx.le))
  intro u hu
  exact ⟨_,(hd _ ⟨hx.trans hu.1,hu.2⟩).neg,
     neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hs _ hu)))⟩
end Leg

def Falling (h k : ℝ) (W V : ℝ→ℝ) :=
    ∀ x y, 0 < x → x < y → y ≤ h → y ≤ k → W y < V y → W x < V x

theorem order (i : Leg h ε W) (e : Leg k ε V) (he : i.v 0=e.v 0) (hs : Falling h k W V)
    (ht : h ≤ k → W h < V h) :
    k ≤ h ∧ ∀ x∈Ioo 0 k, e.v x < i.v x := by
  rcases le_or_gt h k with hh|hh
  · have hu (x : ℝ) (hx : x∈Ioo 0 h) : e.v x < i.v x :=
      i.after e hx.1 hx.2 (hx.2.le.trans hh) he
       (fun _ hy => hs _ _ hy.1 (hy.2.trans hx.2) le_rfl hh (ht hh))
    have hz := nonneg_end i.H (i.cont.sub (e.cont.mono (Icc_subset_Icc_right hh)))
       (fun x hx => sub_pos.mpr (hu x hx))
    have hw : h=k := by
      refine hh.eq_of_not_lt ?_
      intro hr
      change 0 ≤ i.v h -e.v h at hz
      rw [i.rest] at hz
      linarith only [hz,e.pos h ⟨i.H.le,hr⟩]
    refine ⟨hw.ge,fun x hx => hu x ⟨hx.1,?_⟩⟩
    exact hx.2.trans_le hw.ge
  refine ⟨hh.le,fun x hx => ?_⟩
  by_cases hw : W x < V x
  · exact i.after e hx.1 (hx.2.trans hh) hx.2.le he
      (fun _ hy => hs _ _ hy.1 hy.2 (hx.2.trans hh).le hx.2.le hw)
  exact i.before e hx.1 hx.2 hh
      (fun _ hy => le_of_not_gt (fun hg => hw (hs _ _ hx.1 hy.1 (hy.2.trans hh).le hy.2.le hg)))

structure Wing (h : ℝ) (W : ℝ→ℝ) where
  p : Leg h (-1) W
  n : Leg h 1 W

def Wing.work (i : Wing h W) (x : ℝ) := i.n.v x^2/2-i.p.v x^2/2

theorem Wing.C (i : Wing h W) : ContinuousOn i.work (Icc 0 h) :=
  ((i.n.cont.pow 2).div_const 2).sub ((i.p.cont.pow 2).div_const 2)

theorem Wing.D (i : Wing h W) (hx : x∈Ioo 0 h) :
    HasDerivAt i.work (i.n.v x+i.p.v x) x :=
  ((i.n.ode _ hx).fun_sub (i.p.ode _ hx)).congr_deriv (by ring)

theorem Wing.end_zero (i : Wing h W) : i.work h=0 := by rw [Wing.work,i.p.rest,i.n.rest,sub_self]

/-- No finite-time or smoothness condition at either endpoint. -/
theorem excludes (i : Wing h W) (e : Wing k V)
    (hp : i.p.v 0=e.p.v 0) (hn : i.n.v 0=e.n.v 0)
    (hs : Falling h k W V) (ht : h ≤ k → W h < V h) : False := by
  obtain ⟨hh,hp'⟩ := order i.p e.p hp hs ht
  have hn' := (order i.n e.n hn hs ht).2
  have h₀ : i.work 0=e.work 0 := by rw [Wing.work,Wing.work,hp,hn]
  have hx : i.work 0-e.work 0 < i.work k-e.work k := by
    apply rises (f:= i.work-e.work) e.n.H ((i.C.mono (Icc_subset_Icc_right hh)).sub e.C)
    intro x hx
    rw [((i.D ⟨hx.1,hx.2.trans_le hh⟩).sub (e.D hx)).deriv]
    linarith only [hn' _ hx,hp' _ hx]
  have hz : i.work k ≤ i.work h := by
    apply inc hh (i.C.mono (Icc_subset_Icc_left e.p.H.le))
    intro t ht
    have hu : t∈ Ioo 0 h := ⟨e.p.H.trans ht.1,ht.2⟩
    exact ⟨_,i.D hu,add_nonneg (i.n.nn (Ioo_subset_Icc_self hu)) (i.p.nn (Ioo_subset_Icc_self hu))⟩
  linarith only [hx,hz,h₀,i.end_zero,e.end_zero]

end TridentTerminal
