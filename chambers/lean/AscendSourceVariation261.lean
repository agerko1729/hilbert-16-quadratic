/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import AscendNegativeVariation261
import PositiveTests261
import FourCycles.SourceStrip
import Lean

/-!
Positive-degree variation at periodic orbits of a strong source.
The two physical return theorems at the end refer to the affine
family with e velocity increased by max (2q-1) 0 R(A)/A².

This file adapts the return computations from FourCycles at upstream
commit 6d37592575d94f88fe62dfdfc4c5bff25506a7fd. In addition to
the explicit variations, clocks, and physical hypotheses below,
adapt reuses unchanged expressions from the upstream kernel terms,
substituting changed hypotheses and definitions. Every new theorem
is submitted as a declaration with its full type and proof.
-/


/-!
The interior flight starts at the ascending section, traced
backwards from the end of the physical tour. All comparisons use
the same mechanical speed as in FourCycles.ExteriorComparison.
-/

namespace ChamberInterior
open Set Filter FourCycles FourCycles.Variation FourCycles.Variation.Exterior FourCycles.Saddle
open scoped Topology
noncomputable section
variable {p : Params}
def basic (p : Params) := 0 < p.A ∧ 0 < p.q ∧ p.q < 1
def cap (p : Params) := ∀ y ∈ Ioo 0 p.A, slope p y < 1/4

theorem saddleRange (hp : basic p) : p.saddleRange :=
  p.saddleRange_of_positive hp.1 hp.2.1 hp.2.2

theorem increasing (hp : basic p) (hf : cap p) : StrictMonoOn (residual p) (Ioo 0 p.A) := by
  have hr := saddleRange hp
  have hder (y : ℝ) (hy : y ∈ Ioo 0 p.A) :
      HasDerivAt (residual p) (slope p y * heightD p y - heightD p y/4) y :=
    (W_deriv_all p hr (by linarith [hp.2.1]) hy.1 hy.2.ne).sub
      ((height_derivative p hr hy.1).div_const 4)
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun t ht => (hder _ ht).continuousAt.continuousWithinAt)
  rw [interior_Ioo]
  intro y hy
  rw [(hder _ hy).deriv]
  linarith only [mul_lt_mul_of_neg_right (hf y hy) (heightD_left p hy.1 hy.2)]

/-- The perturbation of mechanical speed grows near y=0. Its time
integral is controlled by physical time plus damping time. -/
theorem shift_bound (hp : basic p) {y : ℝ} (hy : y ∈ Ioo 0 p.A) :
    0 < S p y / y ∧ S p y / y ≤ S p p.A / p.A * (1-p.h y) := by
  have hA := hp.1
  have hv := S_pos p hA
  have h₁ : S p y ≤ S p p.A :=
    Real.rpow_le_rpow hy.1.le hy.2.le (sub_nonneg.mpr hp.2.2.le)
  have h₂ : p.A ≤ (1-p.h y)*y := by
    rw [sub_mul,Params.h,div_mul_cancel₀ _ hy.1.ne']
    linarith only [mul_neg_of_neg_of_pos (sub_neg.mpr hy.2) hy.1]
  refine ⟨div_pos (S_pos p hy.1) hy.1, (div_le_iff₀ hy.1).mpr (h₁.trans ?_)⟩
  rw [mul_assoc]
  calc
    _ = (S p p.A / p.A) * p.A := (div_mul_cancel₀ _ hA.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (div_pos hv hA).le

variable {b : ℝ} {h : Trajectory (shift p b)} {t : ℝ}

theorem speed_deriv (hp : basic p) (s : ℝ) (hs : s ∈ Icc 0 h.T) (hne : h.y s ≠ p.A) :
    HasDerivAt (fun t => speed p (h.z t))
      (p.h (h.y s) * (speed p (h.z s) - W p (h.y s)) + b * (S p (h.y s) / h.y s)) s := by
  have hq := (saddleRange hp).2.2.2
  have hy : 0 < h.y s := h.upper s hs
  have dv := ((h.x_rate s hs).mul (h.y_rate s hs)).add_const (p.A*p.t)
  have he := (((S_deriv p hy).comp s (h.y_rate s hs)).mul dv).div
    ((h.y_rate s hs).pow 2) (pow_ne_zero _ hy.ne')
  convert! he using 1
  simp only [Function.comp_apply,Pi.mul_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  unfold speed W Sd Params.h
  rw [p.R_expand hy.ne',Q_eq,Trajectory.P,Params.field_eval]
  simp only [Trajectory.x,Trajectory.y,shift] at hy hne ⊢
  unfold Params.t
  field_simp [hq,mul_comm p.q 2]
  unfold Params.k
  ring

namespace Flight
variable (u : Passages h t)

def elapsed (_ : Passages h t) (x : ℝ) :=
  Real.log (scale p p.A * h.w h.T) - Real.log (scale p (h.y x)*h.w x)
def duration (_ : Passages h t) := Real.log (h.w h.T)-Real.log (h.w t)

theorem elapsed_start : elapsed u h.T = 0 := by simp [elapsed,u.ends]
theorem elapsed_end (hp : basic p) : elapsed u t = duration u := by
  have ha : scale p p.A ≠ 0 := (Real.rpow_pos_of_pos hp.1 _).ne'
  rw [elapsed,u.hits,Real.log_mul ha (h.positive _ ⟨h.pos.le,le_rfl⟩).ne',
    Real.log_mul ha (h.positive _ (Ioo_subset_Icc_self u.cross)).ne',duration]
  ring

include u in
theorem damp (s : ℝ) (hs : s ∈ Ioo t h.T) : p.h (h.y s) < 0 := by
  have hy : 0 < h.y s := h.upper _ ⟨(u.cross.1.trans hs.1).le,hs.2.le⟩
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr (u.below _ hs)) (by linarith)) hy

theorem elapsed_rate (hp : basic p) (s : ℝ) (hs : s ∈ Icc t h.T) :
    HasDerivAt (elapsed u) (p.h (h.y s)) s := by
  have ht := (Icc_subset_Icc_left u.cross.1.le) hs
  have hy : 0 < h.y s := h.upper _ ht
  have hc : 0 < scale p (h.y s) := Real.rpow_pos_of_pos hy _
  have hw := h.positive _ ht
  have ha := h.trace_eq_general ⟨hp.1,hp.2.1⟩ s ht
  change _ = (1+2*p.q) * h.Q s / h.y s + p.h (h.y s) at ha
  have d := ((scale_rate p hy).comp s (h.y_rate _ ht)).mul (h.weight _ ht)
  have he := (d.log (mul_pos hc hw).ne').const_sub (Real.log (scale p p.A*h.w h.T))
  convert! he using 1
  simp only [Function.comp_apply,Pi.mul_apply,ha]
  field_simp
  ring

theorem anti (hp : basic p) : StrictAntiOn (elapsed u) (Icc t h.T) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun s hs =>
    (elapsed_rate u hp s hs).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  exact fun s hs => (elapsed_rate u hp _ (Ioo_subset_Icc_self hs)).deriv.symm ▸ damp u s hs

theorem duration_pos (hp : basic p) : 0 < duration u := by
  have v := anti u hp ⟨le_rfl,u.cross.2.le⟩ ⟨u.cross.2.le,le_rfl⟩ u.cross.2
  rwa [elapsed_start,elapsed_end u hp] at v

def elapsedInv (hp : basic p) : DoubleParams.Pullback (elapsed u) t h.T 0 (duration u) :=
  Classical.choice (DoubleParams.Pullback.of_anti u.cross.2.le
    (fun s hs => (elapsed_rate u hp s hs).continuousAt.continuousWithinAt)
    (anti u hp) (elapsed_end u hp) (elapsed_start u))

variable (hp : basic p)
def time := (elapsedInv u hp).x
def Y (s : ℝ) := h.y (time u hp s)
def M (s : ℝ) := Saddle.height p (Y u hp s)
def v (s : ℝ) := speed p (h.z (time u hp s))

theorem time_start : time u hp 0 = h.T := by
  have hx := (elapsedInv u hp).left h.T ⟨u.cross.2.le,le_rfl⟩
  rwa [elapsed_start] at hx

theorem time_end : time u hp (duration u) = t :=
  elapsed_end u hp ▸ (elapsedInv u hp).left _ ⟨le_rfl,u.cross.2.le⟩

theorem m_start : M u hp 0 = 0 := by simp [M,Y,time_start,u.ends,Saddle.height_zero]
theorem m_end : M u hp (duration u) = 0 := by simp [M,Y,time_end,u.hits,Saddle.height_zero]

theorem range_time {s : ℝ} (hs : s ∈ Icc 0 (duration u)) : time u hp s ∈ Icc 0 h.T :=
  Icc_subset_Icc_left u.cross.1.le ((elapsedInv u hp).closed hs)
theorem range_Y {s : ℝ} (hs : s ∈ Ioo 0 (duration u)) : Y u hp s ∈ Ioo 0 p.A :=
  ⟨h.upper _ (range_time u hp (Ioo_subset_Icc_self hs)),u.below _ ((elapsedInv u hp).interior hs)⟩

theorem m_nonneg {s : ℝ} (hs : s ∈ Icc 0 (duration u)) : 0 ≤ M u hp s := by
  rcases hs.1.eq_or_lt with he|hl
  · simp [←he,m_start]
  rcases hs.2.eq_or_lt with he|hr
  · simp [he,m_end]
  have hy := range_Y u hp ⟨hl,hr⟩
  have hh := Saddle.height_anti p (saddleRange hp) ⟨hy.1,hy.2.le⟩ ⟨hp.1,le_rfl⟩ hy.2
  rw [Saddle.height_zero] at hh
  exact hh.le

theorem m_cont : ContinuousOn (M u hp) (Icc 0 (duration u)) := by
  intro s hs
  have ht := range_time u hp hs
  have hu := (Saddle.height_derivative p (saddleRange hp) (h.upper _ ht)).continuousAt
  exact (hu.comp_of_eq (h.y_rate _ ht).continuousAt rfl).comp_continuousWithinAt ((elapsedInv u hp).cont _ hs)

theorem v_cont : ContinuousOn (v u hp) (Icc 0 (duration u)) := by
  intro s hs
  have ht := range_time u hp hs
  have hu := speed_cont p _ (h.upper _ ht)
  exact (hu.comp (h.solution _ ht).continuousAt).comp_continuousWithinAt ((elapsedInv u hp).cont _ hs)

theorem time_rate {s : ℝ} (hs : s ∈ Ioo 0 (duration u)) :
    HasDerivAt (time u hp) (p.h (Y u hp s))⁻¹ s :=
  (elapsedInv u hp).deriv hs (elapsed_rate u hp _ ((elapsedInv u hp).closed (Ioo_subset_Icc_self hs)))
    (damp u _ ((elapsedInv u hp).interior hs)).ne

theorem m_rate {s : ℝ} (hs : s ∈ Ioo 0 (duration u)) : HasDerivAt (M u hp) (v u hp s) s := by
  have ht := range_time u hp (Ioo_subset_Icc_self hs)
  have hy : 0 < h.y (time u hp s) := h.upper _ ht
  have hd := (Saddle.height_derivative p (saddleRange hp) hy).comp _ (h.y_rate _ ht)
  convert! hd.comp s (time_rate u hp hs) using 1
  have he : h.y (time u hp s) < p.A := (range_Y u hp hs).2
  unfold v Y
  rw [speed_eq]
  unfold Saddle.heightD Params.h
  field_simp [(sub_neg.mpr he).ne]

theorem v_rate {s : ℝ} (hs : s ∈ Ioo 0 (duration u)) :
    HasDerivAt (v u hp) (v u hp s - Saddle.W p (Y u hp s) +
      b * (Saddle.S p (Y u hp s) / Y u hp s) / p.h (Y u hp s)) s := by
  have ht := range_time u hp (Ioo_subset_Icc_self hs)
  have ha := range_Y u hp hs
  have hd := (speed_deriv hp _ ht ha.2.ne).comp s (time_rate u hp hs)
  have he : p.h (Y u hp s) ≠ 0 := (damp u _ ((elapsedInv u hp).interior hs)).ne
  convert! hd using 1
  unfold v Y at *
  field_simp

def response (s : ℝ) := v u hp s - M u hp s / 2

theorem response_cont : ContinuousOn (response u hp) (Icc 0 (duration u)) :=
  (v_cont u hp).sub ((m_cont u hp).div_const _)

theorem response_start : response u hp 0 = speed p (h.z 0) := by
  simp [response,m_start,v,time_start,h.closed]

theorem response_rate {s : ℝ} (hs : s ∈ Ioo 0 (duration u)) :
    HasDerivAt (response u hp) (response u hp s/2-residual p (Y u hp s) +
      b * (Saddle.S p (Y u hp s) / Y u hp s) / p.h (Y u hp s)) s := by
  convert! (v_rate u hp hs).sub ((m_rate u hp hs).div_const 2) using 1
  unfold response Exterior.residual M
  ring

def correction (s : ℝ) := |b| * (Saddle.S p p.A / p.A) * (h.T-time u hp s+s)

theorem corrected_response {s : ℝ} (hs : s ∈ Ioo 0 (duration u)) :
    ∃ d, response u hp s/2-residual p (Y u hp s) ≤ d ∧
      HasDerivAt (response u hp + correction u hp) d s := by
  have hd := (response_rate u hp hs).add
    ((((time_rate u hp hs).const_sub h.T).add (hasDerivAt_id s)).const_mul (|b| * (Saddle.S p p.A / p.A)))
  refine ⟨_,?_,hd⟩
  let y := Y u hp s
  have hy := range_Y u hp hs
  obtain ⟨h₁,h₂⟩ := shift_bound hp hy
  have hz : b * (Saddle.S p y / y) - |b| * (Saddle.S p p.A / p.A)*(1-p.h y) ≤ 0 := by
    linarith only [mul_le_mul_of_nonneg_right (le_abs_self b) h₁.le,
      mul_le_mul_of_nonneg_left h₂ (abs_nonneg b)]
  have hv : p.h y < 0 := damp u _ ((elapsedInv u hp).interior hs)
  have hh : (1-p.h y)/p.h y = (p.h y)⁻¹-1 := by field_simp [hv.ne]
  have he := div_nonneg_of_nonpos hz hv.le
  rw [sub_div,mul_div_assoc (|b| * _),hh] at he
  change _ ≤ _ + b * (Saddle.S p y/y)/p.h y + (|b| *(Saddle.S p p.A/p.A))*(-(p.h y)⁻¹+1)
  linarith only [he]

variable {r : ℝ} {k : Trajectory (shift p 0)} (i : Passages k r)

/-- A quantitative duration comparison. The launch-speed gap must
exceed the uniform error from the changed force. -/
theorem gain (hf : cap p) {a : ℝ} (ha : 0 < a)
    (hgap : a+|b| *(Saddle.S p p.A/p.A)*(h.T+(duration i)) < speed p (h.z 0) - speed p (k.z 0)) :
    (duration i) < (duration u) ∧ a*(duration i) ≤ M u hp (duration i) := by
  let T := min (duration i) (duration u)
  have ht : 0 < T := lt_min (duration_pos i hp) (duration_pos u hp)
  have hti : T ≤ (duration i) := min_le_left _ _
  have htu : T ≤ (duration u) := min_le_right _ _
  have sub₁ : Icc 0 T ⊆ Icc 0 (duration i) := Icc_subset_Icc_right hti
  have sub₂ : Icc 0 T ⊆ Icc 0 (duration u) := Icc_subset_Icc_right htu
  have int₁ : Ioo 0 T ⊆ Ioo 0 (duration i) := Ioo_subset_Ioo_right hti
  have int₂ : Ioo 0 T ⊆ Ioo 0 (duration u) := Ioo_subset_Ioo_right htu
  let X := M u hp - M i hp
  let Z := response u hp - response i hp
  let E := correction u hp
  have hx : ContinuousOn X (Icc 0 T) := ((m_cont u hp).mono sub₂).sub ((m_cont i hp).mono sub₁)
  have hz : ContinuousOn Z (Icc 0 T) :=
    ((response_cont u hp).mono sub₂).sub ((response_cont i hp).mono sub₁)
  have he : ContinuousOn E (Icc 0 T) := continuousOn_const.mul ((continuousOn_const.sub ((elapsedInv u hp).cont.mono sub₂)).add continuousOn_id)
  have hc : a*T ≤ X T := by
    apply ChamberNegativeVariation.copy.FourCycles.Variation.cooperative ht ha hx hz he
    · intro s hs
      convert! (m_rate u hp (int₂ hs)).sub (m_rate i hp (int₁ hs)) using 1
      change (v u hp s - M u hp s/2) - (v i hp s - M i hp s/2) +
        (M u hp s - M i hp s)/2 = _
      ring
    · intro s hs hX hZ
      let y := Y u hp s
      let z := Y i hp s
      have hy : y ∈ Ioo 0 p.A := range_Y u hp (int₂ hs)
      have hz : z ∈ Ioo 0 p.A := range_Y i hp (int₁ hs)
      have hyz : y ≤ z := by
        by_contra! hlt
        exact (Saddle.height_anti p (saddleRange hp) ⟨hz.1,hz.2.le⟩ ⟨hy.1,hy.2.le⟩ hlt).not_ge (sub_nonneg.mp hX)
      have hd := (increasing hp hf).monotoneOn hy hz hyz
      obtain ⟨d,hd',dh⟩ := corrected_response u hp (int₂ hs)
      have di := response_rate i hp (int₁ hs)
      simp only [zero_mul,zero_div,add_zero] at di
      have df := dh.sub di
      rw [show response u hp + correction u hp - response i hp = Z+E by unfold Z E; abel] at df
      refine ⟨_,?_,df⟩
      change a ≤ response u hp s - response i hp s at hZ
      dsimp only [y,z] at hd
      linarith
    · intro s hs
      have hh : h.T-time u hp s ≤ h.T := sub_le_self _ (range_time u hp (sub₂ hs)).1
      have hk : 0 ≤ |b| * (Saddle.S p p.A / p.A) :=
        mul_nonneg (abs_nonneg _) (div_pos (Saddle.S_pos p hp.1) hp.1).le
      simp only [Z,E,Pi.sub_apply,response_start,correction]
      linarith [mul_le_mul_of_nonneg_left (add_le_add hh (sub₁ hs).2) hk]
    · simp [X,m_start]
    · simp [E,correction,time_start]
  have hf : (duration i) < (duration u) := by
    by_contra! hn
    have hm := m_nonneg i hp ⟨ht.le,hti⟩
    have hg : M u hp T = 0 := by rw [show T = (duration u) from min_eq_right hn,m_end]
    simp only [X,Pi.sub_apply,hg] at hc
    linarith [mul_pos ha ht]
  refine ⟨hf,?_⟩
  simpa only [T,min_eq_left hf.le,X,Pi.sub_apply,m_end,sub_zero] using hc

include u hp in
theorem quantitative (hf : cap p) (hk : k.w k.T = 1) {a B : ℝ} (ha : 0 < a) (hB : 0 < B)
    (hgap : a+|b| *(Saddle.S p p.A/p.A)*(h.T+(duration i)) < speed p (h.z 0) - speed p (k.z 0))
    (hbound : ∀ s ∈ Icc 0 h.T, -B ≤ speed p (h.z s)) :
    h.w t ≤ h.w h.T*k.w r / (1+a*(duration i)/B) := by
  obtain ⟨hl,hv⟩ := gain u hp i hf ha hgap
  have h₀ := duration_pos i hp
  have he : Icc (duration i) (duration u) ⊆ Icc 0 (duration u) := Icc_subset_Icc_left h₀.le
  obtain ⟨s,hs,hd⟩ := exists_hasDerivAt_eq_slope (M u hp) (v u hp) hl
    ((m_cont u hp).mono he) (fun t ht => m_rate u hp ⟨h₀.trans ht.1,ht.2⟩)
  have hy := hbound _ (range_time u hp (he (Ioo_subset_Icc_self hs)))
  change -B ≤ v u hp s at hy
  rw [hd,m_end u,le_div_iff₀ (sub_pos.mpr hl)] at hy
  have hx : a*(duration i)/B ≤ (duration u)-(duration i) :=
    (div_le_iff₀ hB).mpr (by linarith only [hy,hv])
  have hu := h.positive _ (Ioo_subset_Icc_self u.cross)
  have hi := k.positive _ (Ioo_subset_Icc_self i.cross)
  have ee : Real.exp ((duration u)-(duration i)) = h.w h.T*k.w r / h.w t := by
    rw [duration,duration,hk,Real.log_one]
    rw [show Real.log (h.w h.T)-Real.log (h.w t)-(0-Real.log (k.w r)) =
        (Real.log (h.w h.T)+Real.log (k.w r))-Real.log (h.w t) by ring,
      Real.exp_sub, Real.exp_add,Real.exp_log (h.positive _ ⟨h.pos.le,le_rfl⟩),Real.exp_log hi,Real.exp_log hu]
  have hz : 1+a*(duration i)/B ≤ h.w h.T*k.w r / h.w t := by
    rw [←ee]
    linarith [Real.add_one_le_exp ((duration u)-(duration i))]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [le_div_iff₀ hu] at hz
  linarith

include i in
theorem same_order {g : Trajectory (shift p 0)} {s : ℝ}
    (j : Passages g s) (hp : basic p) (hf : cap p) (hk : k.w k.T = 1) (hg : g.w g.T = 1) (hstart : k.x 0 < g.x 0) :
    g.w s < k.w r := by
  have ha : 0 < speed p (g.z 0) - speed p (k.z 0) := by
    rw [speed_at p _ j.starts,speed_at p _ i.starts]
    exact sub_pos.mpr (mul_lt_mul_of_pos_left (add_lt_add_left hstart _) (div_pos (Saddle.S_pos p hp.1) hp.1))
  obtain ⟨a,ha,hu⟩ := exists_between ha
  have he := (gain j hp i hf ha (by simpa using hu)).1
  simp only [duration,hk,hg,Real.log_one,zero_sub] at he
  exact (Real.log_lt_log_iff (g.positive _ (Ioo_subset_Icc_self j.cross))
    (k.positive _ (Ioo_subset_Icc_self i.cross))).mp (neg_lt_neg_iff.mp he)

end Flight
end
end ChamberInterior

namespace ChamberSourceVariation
open FourCycles FourCycles.Variation FourCycles.Restoration Set Filter MeasureTheory
open scoped Topology
noncomputable section

def upper : ℝ := 1
def angular (p : Params) := 0 < p.q ∧ p.q < 1
def strict (p : Params) := p.α < 0
def admissible (p : Params) := 0 < p.A ∧ angular p ∧ strict p
def sel (p : Params) := if p.q ≤ 1/2 then (0:ℝ) else 1/p.A
def mix (p : Params) (y : ℝ) := 1 + sel p * (y-p.A)
def added (p : Params) := κ p * sel p * (1-2*p.q)
def cross (p : Params) := (2*p.q-1)*sel p/p.A

/-- The mixed term makes the first direction agree with the restored
direction at every horizontal translate, up to a horizontal constant.
It leaves both first variations unchanged at zero parameters. -/
def vary (p : Params) (ab : Plane) : Params :=
  ⟨p.q,p.C,p.A+ab.1*p.direction.A,
    p.e+ab.1*(p.direction.e+added p+ab.2*cross p),p.j+ab.1*p.direction.j+ab.2⟩

theorem added_eq (p : Params) : added p = max (2*p.q-1) 0 * p.R p.A / p.A^2 := by
  unfold added sel κ
  split_ifs with h
  · rw [max_eq_right (by linarith)]
    simp
  · rw [max_eq_left (by linarith)]
    ring

theorem basic {p : Params} (h : admissible p) : ChamberInterior.basic p := ⟨h.1,h.2.1⟩
theorem coefficient_neg {p : Params} (h : admissible p) : κ p < 0 := by
  have hA := h.1
  have hα : p.α < 0 := h.2.2
  rw [Params.α,div_lt_iff₀ (by linarith),zero_mul] at hα
  exact div_neg_of_neg_of_pos hα hA

namespace copy.FourCycles
@[simp] theorem Params.vary_zero (p : Params) : vary p 0 = p := by simp [vary]

theorem Params.vary_eventually (p : Params) (ha : admissible p) :
    ∀ᶠ ab in 𝓝 0, admissible (vary p ab) := by
  have hA : ContinuousAt (fun u => (vary p u).A) 0 := by unfold vary; fun_prop
  have hp := ha.1
  have hh : 0 < 1+2*p.q := by linarith only [ha.2.1.1]
  have h₀ : 0 < (vary p 0).A := by rw [Params.vary_zero]; exact ha.1
  have hy : ContinuousAt (fun u => (vary p u).xNull (vary p u).A) 0 :=
    hA.neg.div (continuousAt_const.mul hA) (mul_pos hh h₀).ne'
  have hr : ContinuousAt (fun u => (vary p u).α) 0 := by
    have he : ContinuousAt (fun u => (vary p u).e) 0 := by unfold vary; fun_prop
    have hj : ContinuousAt (fun u => (vary p u).j) 0 := by unfold vary; fun_prop
    have hv : ContinuousAt (fun u => (vary p u).R (vary p u).A) 0 := by
      have hq : ContinuousAt (fun u => (vary p u).q) 0 := continuousAt_const
      have hc : ContinuousAt (fun u => (vary p u).C) 0 := continuousAt_const
      unfold Params.R
      fun_prop
    exact hv.neg.div (continuousAt_const.add hA) (by positivity)
  have h₁ : (vary p 0).α < 0 := by rw [Params.vary_zero]; exact ha.2.2
  filter_upwards [continuousAt_const.eventually_lt hA h₀,
    hr.eventually_lt continuousAt_const h₁] with u hu hv
  exact ⟨hu,ha.2.1,hv⟩

namespace Variation
variable {p : Params}

theorem Exterior.saddleRange (h : admissible p) : p.saddleRange := ChamberInterior.saddleRange (basic h)
theorem vary_shift (p : Params) (b : ℝ) : vary p (0,b) = shift p b := by simp [vary,shift]
theorem vary_smooth (p : Params) : ContDiff ℝ 2 (fun u : Input => Flow.coefficients (vary p u.2).field) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [Flow.coefficients,vary,Params.field] <;> fun_prop

def restored (p : Params) (z : Plane) := _root_.FourCycles.Variation.restored p z + (added p*z.2,0)
def dilated (p : Params) (z : Plane) := _root_.FourCycles.Variation.dilated p z + κ p*sel p*z.2^2

theorem corrected (p : Params) (b : ℝ) (z : Plane) :
    restored p z + (b*cross p*z.2,0) = restored (shift p b) z + offset p b • ((1,0) : Plane) := by
  have hs : sel (shift p b) = sel p := rfl
  have he : (shift p b).R p.A = p.R p.A+b := by simp [shift,Params.R,Params.xNull];ring
  have hv : added p + b*cross p = added (shift p b) := by
    unfold added cross κ
    rw [hs,show (shift p b).A = p.A from rfl,show (shift p b).q = p.q from rfl,he]
    ring
  unfold restored
  rw [_root_.FourCycles.Variation.corrected p b z,←hv]
  ext <;> simp; ring

theorem dilated_rate_general {p : Params} (hp : 0 < p.A ∧ 0 < p.q) {z : ℝ → Plane} {t : ℝ}
    (h : HasDerivAt z (p.field.eval (z t)) t) :
    HasDerivAt (fun s => dilated p (z s))
      (p.field.trace (z t)*dilated p (z t)-wedge (p.field.eval (z t)) (restored p (z t))
       - b₀ p*(p.field.eval (z t)).2-κ p*(z t).2*(1+(z t).2)*mix p (z t).2) t := by
  have hu := _root_.FourCycles.Variation.dilated_rate_general hp h
  have hv : HasDerivAt (fun s => (z s).2) (p.field.eval (z t)).2 t :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := z t)).comp_hasDerivAt t h
  convert! hu.add ((hv.pow 2).const_mul (κ p * sel p)) using 1
  have hd : 1+2*p.q ≠ 0 := by linarith [hp.2]
  rw [Params.field_eval]
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,dilated,restored,
    wedge,added,mix,Field.trace,Params.field,Poly.dx,Poly.dy,Prod.fst_add,Prod.snd_add]
  field_simp [hd,mul_comm p.q 2]
  ring

def Trajectory.numerator (h : Trajectory p) := ∫ t in 0..h.T, h.w t * h.y t * (1+h.y t)*mix p (h.y t)
def Trajectory.S (h : Trajectory p) := Trajectory.numerator h / h.horizontal

theorem Trajectory.continuous_num (h : Trajectory p) :
    ContinuousOn (fun t => h.w t*h.y t*(1+h.y t)*mix p (h.y t)) (Icc 0 h.T) := by
  have hy : ContinuousOn h.y (Icc 0 h.T) := fun t ht => (h.y_rate t ht).continuousAt.continuousWithinAt
  exact h.continuous_num.mul (continuousOn_const.add (continuousOn_const.mul (hy.sub continuousOn_const)))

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
  have hk := coefficient_neg hp
  simp [κ,hw'] at hk

structure Column {p : Params} (h : Trajectory p) (s : Plane) (a b d : ℝ) where
  ξ : ℝ → Plane
  dt : ℝ
  ode : ∀ t ∈ Icc 0 h.T, HasDerivAt ξ (Retention.jac p.field (h.z t) (ξ t) +
    (a • restored p (h.z t) + b • ((1,0) : Plane))) t
  terminal : ξ h.T = ξ 0 + d • s + dt • p.field.eval (h.z 0)

namespace Column

variable {p : Params} {h : Trajectory p} {s : Plane} {a b d : ℝ} (v : Column h s a b d)

def endpoint := wedge (p.field.eval (h.z 0)) (v.ξ 0) + a * dilated p (h.z 0)

/-- Exact period identity. The last term records the moving section and
the dilation of the affine coefficient change at a nonneutral orbit. -/
theorem integrated_general (hp : 0 < p.A ∧ 0 < p.q) :
    h.w h.T * (-wedge (p.field.eval (h.z 0)) s) * d =
      (a * b₀ p + b) * h.horizontal + a * κ p * Trajectory.numerator h + (h.w h.T - 1) * v.endpoint := by
  let k := fun t => h.w t * (wedge (p.field.eval (h.z t)) (v.ξ t) + a * dilated p (h.z t))
  have hd (t : ℝ) (ht : t ∈ uIcc 0 h.T) :
      HasDerivAt k (-(a*b₀ p+b) * (h.w t * h.Q t) - (a * κ p) * (h.w t*h.y t*(1+h.y t)*mix p (h.y t))) t := by
    rw [uIcc_of_le h.pos.le] at ht
    have h₁ := Retention.variation_rate p.field (h.solution t ht) (v.ode t ht)
    have h₂ := (dilated_rate_general hp (h.solution t ht)).const_mul a
    convert! (h.weight t ht).mul (h₁.add h₂) using 1
    simp only [Pi.add_apply,wedge,Trajectory.Q,Trajectory.y,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have hh := h.continuous_Q
  have hn := Trajectory.continuous_num h
  rw [←uIcc_of_le h.pos.le] at hh hn
  have h₁ := hh.intervalIntegrable (μ := volume) |>.const_mul (-(a*b₀ p+b))
  have h₂ := hn.intervalIntegrable (μ := volume) |>.const_mul (a*κ p)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (h₁.sub h₂)
  rw [intervalIntegral.integral_sub h₁ h₂,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at he
  change -(a*b₀ p+b)*h.horizontal-(a*κ p)*Trajectory.numerator h = k h.T-k 0 at he
  simp only [k,h.start,h.closed,v.terminal,wedge,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at he
  unfold endpoint wedge
  linear_combination he

end Column
structure Columns (p : Params) (a b : ℝ) where
  path : Trajectory p
  sec : Plane
  orientation : wedge (p.field.eval (path.z 0)) sec < 0
  first : Column path sec 1 0 a
  second : Column path sec 0 1 b

end Variation
end copy.FourCycles
end

open Lean

private def intended (n : Name) : Name :=
  if n == `FourCycles.Params.vary then `ChamberSourceVariation.vary
  else if n == `FourCycles.Params.admissible then `ChamberSourceVariation.admissible
  else if n == `FourCycles.Params.angular then `ChamberSourceVariation.angular
  else if n == `FourCycles.Params.strict then `ChamberSourceVariation.strict
  else if n.toString.endsWith ".congr_simp" || n.toString.endsWith ".eq_1" then
    `ChamberSourceVariation.copy ++ n ++ `raw
  else `ChamberSourceVariation.copy ++ n

private def replacement (env : Environment) (n : Name) : Name :=
  let plain := privateToUserName n
  if env.contains (intended n) then intended n
  else if plain != n && env.contains (intended plain) then intended plain
  else n

private partial def rewriteTerms (x : Expr) (env : Environment) : Expr :=
  x.replace fun y => do
    if y.isAppOfArity `And 2 then
      let b := y.appFn!.appArg!
      if b.isAppOfArity `LT.lt 4 && b.appFn!.appArg!.isAppOf `FourCycles.Params.q &&
          b.appArg!.isAppOf `HDiv.hDiv && y.appArg!.isAppOf `And then
        return mkApp b.appFn! (.const `ChamberSourceVariation.upper [])
    match y with
    | .const n lvls =>
      let name := replacement env n
      if name != n then some (.const name lvls) else none
    | .proj n i e =>
      let name := replacement env n
      if name != n then some (.proj name i (rewriteTerms e env)) else none
    | _ => none

private partial def adaptOne (n : Name) : StateT NameSet CoreM Unit := do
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
run_cmd Lean.Elab.Command.liftCoreM (adapt [`Columns.values,
    `Columns.defect,
    `Maps.weight,
    `Maps.normal])

end ChamberSourceVariation

namespace ChamberSourceVariation
open FourCycles FourCycles.Variation FourCycles.Restoration Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace copy.FourCycles.Variation
structure Regular (m : Maps) (p : Params) (D : Family) (u : Input) : Prop where
  period_pos : 0 < m.time u
  chart : ContDiffAt ℝ 2 m.sec u
  dtime : ContDiffAt ℝ 1 m.time u
  ddisp : ContDiffAt ℝ 2 D u
  start : ∀ᶠ y in 𝓝 u, m.z (0,y) = m.sec y
  returns : ∀ᶠ y in 𝓝 u, m.z (m.time y,y) = m.sec (y + D y • radial)
  orientation : 0 < Maps.normal m p u
  upper : ∀ t ∈ Icc 0 (m.time u), 0 < (m.run u t).2
  smooth : ∀ t ∈ Icc 0 (m.time u), ContDiffAt ℝ 2 m.z (t,u)
  ode : ∀ t ∈ Icc 0 (m.time u), ∀ᶠ w in 𝓝 (t,u),
    HasDerivAt (fun s => m.z (s,w.2)) ((vary p w.2.2).field.eval (m.z w)) w.1

namespace Regular

variable {m : Maps} {p : Params} {D : Family} {u : Input} (h : Regular m p D u)

private def line (u : Input) (v : Input) (t : ℝ) : Input := u + t • v

private lemma lineD (v : Input) : HasDerivAt (line u v) v 0 := by
  simpa only [id_eq,one_smul] using! ((hasDerivAt_id (0:ℝ)).smul_const v).const_add u

@[simp] private lemma line_zero (v : Input) : line u v 0 = u := by simp [line]

private lemma line_lim (v : Input) : Tendsto (line u v) (𝓝 0) (𝓝 u) := by
  simpa using (lineD (u := u) v).continuousAt.tendsto

variable {t : ℝ}

include h in
theorem solution (ht : t ∈ Icc 0 (m.time u)) : HasDerivAt (m.run u) ((vary p u.2).field.eval ((m.run u) t)) t := by
  exact (h.ode t ht).self_of_nhds

private lemma mixed {w : ℝ × Input} {ψ : ℝ → ℝ × Input} {c : ℝ} {u v : ℝ × Input}
    (hs : ContDiffAt ℝ 2 m.z w) (dψ : HasDerivAt ψ u c) (e : ψ c = w) :
    HasDerivAt (fun t => fderiv ℝ m.z (ψ t) v) (fderiv ℝ (fderiv ℝ m.z) w u v) c := by
  have hc : ContDiffAt ℝ 1 (fderiv ℝ m.z) w := hs.fderiv_right (by norm_num)
  have hd := (hc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq c dψ e.symm
  simpa only [Function.comp_apply,map_zero,add_zero] using hd.clm_apply (hasDerivAt_const c v)

include h in
private lemma time_partial (ht : t ∈ Icc 0 (m.time u)) :
    ∀ᶠ w in 𝓝 (t,u), fderiv ℝ m.z w (1,0) = (vary p w.2.2).field.eval (m.z w) := by
  filter_upwards [(h.smooth t ht).eventually (by simp),h.ode t ht] with w hw he
  have hv := (hw.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt w.1
    ((hasDerivAt_id w.1).prodMk (hasDerivAt_const w.1 w.2))
  exact hv.unique he

include h in
private lemma line_arc (ht : t ∈ Icc 0 (m.time u)) (v : Input) :
    HasDerivAt (fun s => m.z (t,line u v s)) (m.column u v t) 0 :=
  ((h.smooth t ht).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const 0 t).prodMk (lineD v)) (by simp)

def vector (p : Params) (u v : Input) (z : Plane) :=
  v.2.1 • restored p z + v.2.2 • ((1,0) : Plane) +
    ((v.2.1*u.2.2 + u.2.1*v.2.2)*cross p*z.2,0)

private lemma increment (v : Input) (s : ℝ) (z : Plane) :
    (vary p (line u v s).2).field.eval z =
      (vary p u.2).field.eval z + s • vector p (line u v (s/2)) v z := by
  rw [Params.field_eval,Params.field_eval]
  ext <;> simp [line,vector,vary,restored,_root_.FourCycles.Variation.restored,
    Params.t,div_eq_mul_inv] <;> ring

include h in
theorem columnD (ht : t ∈ Icc 0 (m.time u)) (v : Input) :
    HasDerivAt (m.column u v) (Retention.jac (vary p u.2).field (m.run u t) (m.column u v t) +
      vector p u v (m.run u t)) t := by
  let S := fderiv ℝ (fderiv ℝ m.z) (t,u)
  have hc := h.smooth t ht
  have hs : IsSymmSndFDerivAt ℝ m.z (t,u) := hc.isSymmSndFDerivAt (by simp)
  have hm : HasDerivAt (m.column u v) (S (1,0) (0,v)) t :=
    mixed hc ((hasDerivAt_id t).prodMk (hasDerivAt_const t u)) rfl
  have hp := (hasDerivAt_const (0:ℝ) t).prodMk (lineD (u := u) v)
  have hn := mixed (v := (1,0)) hc hp (by simp)
  have hd := h.line_arc ht v
  let B := fun s => vector p (line u v (s/2)) v (m.z (t,line u v s))
  have dy : DifferentiableAt ℝ B 0 := by
    have hh : DifferentiableAt ℝ (fun s => m.z (t,line u v s)) 0 := hd.differentiableAt
    have hv : DifferentiableAt ℝ (fun s => line u v (s/2)) 0 := by unfold line; fun_prop
    unfold B vector restored _root_.FourCycles.Variation.restored
    fun_prop
  have eq : ∀ᶠ s in 𝓝 (0:ℝ), fderiv ℝ m.z (t,line u v s) (1,0) =
      (vary p u.2).field.eval (m.z (t,line u v s)) + s • B s := by
    have lim : Tendsto (fun s => (t,line u v s)) (𝓝 0) (𝓝 (t,u)) := by
      simpa using hp.continuousAt.tendsto
    filter_upwards [lim.eventually (h.time_partial ht)] with s he
    exact he.trans (increment v s _)
  have hh := (Retention.field_rate (vary p u.2).field hd).add ((hasDerivAt_id 0).smul dy.hasDerivAt)
  have he := hn.unique (hh.congr_of_eventuallyEq eq)
  simp only [id_eq,zero_smul,one_smul,zero_add,B,zero_div,line_zero] at he
  rw [show S (1,0) (0,v) = S (0,v) (1,0) from hs _ _] at hm
  exact he ▸ hm

set_option maxHeartbeats 10000000 in
run_cmd Lean.Elab.Command.liftCoreM (adapt [`Regular.initial,
    `Regular.terminal,
    `Regular.closed,
    `Regular.weight_zero,
    `Regular.weightD])
include h in
theorem homogeneous (s : ℝ) (hs : s ∈ Icc 0 (m.time u)) :
    Maps.weight m p u s * wedge ((vary p u.2).field.eval (m.run u s)) (m.column u radial s) =
      -Maps.normal m p u := by
  let F := (vary p u.2).field
  let A := fun t => Maps.weight m p u t * wedge (F.eval (m.run u t)) (m.column u radial t)
  have hd (t : ℝ) (ht : t ∈ Icc 0 (m.time u)) : HasDerivAt A 0 t := by
    have dc := h.columnD ht radial
    rw [show vector p u radial (m.run u t) = 0 by simp [vector,radial]] at dc
    have hh := (h.weightD ht).mul (Retention.variation_rate F (h.solution ht) dc)
    convert! hh using 1
    simp [F,wedge]
    ring
  have he : A s = A 0 := by
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
      (fun t ht => hd t (by
        rw [uIcc_of_le hs.1] at ht
        exact ⟨ht.1,ht.2.trans hs.2⟩)) intervalIntegrable_const
    simpa only [intervalIntegral.integral_zero,sub_eq_zero] using hi.symm
  have e : m.run u 0 = m.sec u := h.start.self_of_nhds
  exact he.trans (by simp [A,F,Regular.weight_zero,h.initial,e,Maps.normal,Maps.tangent])

variable {x b : ℝ} (w : Regular m p D (point x b)) (hz : D (point x b) = 0)

def path : Trajectory (shift p b) where
  T := m.time (point x b)
  z := m.run (point x b)
  w := Maps.weight m p (point x b)
  pos := w.period_pos
  closed := w.closed hz
  solution := fun t ht => by rw [←vary_shift]; exact w.solution ht
  upper := w.upper
  start := weight_zero
  weight := fun t ht => by rw [←vary_shift]; exact w.weightD ht
  positive := fun _ _ => Real.exp_pos _

def columns : Columns (shift p b)
    (fderiv ℝ D (point x b) (adjusted p b)) (fderiv ℝ D (point x b) drift) where
  path := w.path hz
  sec := m.tangent (point x b)
  orientation := by
    change wedge ((shift p b).field.eval (m.z (0,point x b))) _ < 0
    rw [w.start.self_of_nhds,←vary_shift]
    exact neg_pos.mp w.orientation
  first := {
    ξ := m.column (point x b) (adjusted p b)
    dt := -fderiv ℝ m.time (point x b) (adjusted p b)
    ode := fun t ht => by
      have he := w.columnD ht (adjusted p b)
      have ev (z : Plane) : vector p (point x b) (adjusted p b) z = restored (shift p b) z := by
        have hh := corrected p b z
        ext
        · have ht := congrArg Prod.fst hh
          simp [vector,point,adjusted,change,drift] at *
          linarith only [ht]
        · have ht := congrArg Prod.snd hh
          simp [vector,point,adjusted,change,drift] at *
          exact ht
      rw [ev] at he
      simpa only [path,point,vary_shift,one_smul,zero_smul,add_zero] using he
    terminal := by simpa only [path,point,vary_shift] using w.terminal hz (adjusted p b)
  }
  second := {
    ξ := m.column (point x b) drift
    dt := -fderiv ℝ m.time (point x b) drift
    ode := fun t ht => by
      have he := w.columnD ht drift
      have ed (z : Plane) : vector p (point x b) drift z = (1,0) := by
        ext <;> simp [vector,point,drift]
      rw [ed] at he
      simpa only [path,point,vary_shift,zero_smul,one_smul,zero_add] using he
    terminal := by simpa only [path,point,vary_shift] using w.terminal hz drift
  }

include h

theorem eventually : ∀ᶠ v in 𝓝 u, Regular m p D v := by
  have sc := h.chart.continuousAt
  have st : ContinuousAt m.tangent u :=
    ((h.chart.fderiv_right (m := 1) (by norm_num)).continuousAt).clm_apply continuousAt_const
  have hc : ContinuousAt (Maps.normal m p) u := by
    unfold Maps.normal wedge
    simp only [Params.field_eval,vary]
    fun_prop
  let P := fun (v : Input) (t : ℝ) => 0 < (m.run v t).2 ∧ ContDiffAt ℝ 2 m.z (t,v) ∧
    ∀ᶠ w in 𝓝 (t,v), HasDerivAt (fun s => m.z (s,w.2)) ((vary p w.2.2).field.eval (m.z w)) w.1
  have hv : ∀ᶠ v in 𝓝 u, ∀ t ∈ Icc (0:ℝ) 1, P v (t * m.time v) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hf : ContinuousAt (fun w : Input × ℝ => (w.2 * m.time w.1,w.1)) (u,t) :=
      (continuousAt_snd.mul (h.dtime.continuousAt.comp_of_eq continuousAt_fst rfl)).prodMk
        continuousAt_fst
    have hy : t * m.time u ∈ Icc 0 (m.time u) :=
      ⟨mul_nonneg ht.1 h.period_pos.le,by simpa using mul_le_mul_of_nonneg_right ht.2 h.period_pos.le⟩
    have hu := (h.smooth _ hy).continuousAt.snd.eventually (lt_mem_nhds (h.upper _ hy))
    exact hf.eventually (hu.and (((h.smooth _ hy).eventually (by simp)).and
      (eventually_eventually_nhds.mpr (h.ode _ hy))))
  filter_upwards [h.dtime.continuousAt.eventually (lt_mem_nhds h.period_pos),
    h.chart.eventually (by simp),h.dtime.eventually (by simp),h.ddisp.eventually (by simp),
    eventually_eventually_nhds.mpr h.start,eventually_eventually_nhds.mpr h.returns,
    hc.eventually (lt_mem_nhds h.orientation),hv] with v ht h₁ h₂ h₃ h₄ h₅ h₆ h₇
  have hh (t : ℝ) (hz : t ∈ Icc 0 (m.time v)) : P v t := by
    convert! h₇ (t / m.time v) ⟨div_nonneg hz.1 ht.le,(div_le_one ht).mpr hz.2⟩ using 1
    exact (div_mul_cancel₀ t ht.ne').symm
  exact ⟨ht,h₁,h₂,h₃,h₄,h₅,h₆,fun t hx => (hh t hx).1,fun t hx => (hh t hx).2.1,
    fun t hx => (hh t hx).2.2⟩

end Regular

def Maps.S (m : Maps) (p : Params) (u : Input) : ℝ :=
  (∫ t in 0..m.time u, Maps.weight m p u t * (m.run u t).2 * (1+(m.run u t).2)*mix p (m.run u t).2) /
    (∫ t in 0..m.time u, Maps.weight m p u t * ((vary p u.2).field.eval (m.run u t)).2)

variable {m : Maps} {p : Params} {D : Family} {x b : ℝ}

theorem Regular.path_S (h : Regular m p D (point x b)) (hz : D (point x b) = 0) :
    Trajectory.S (h.path hz) = Maps.S m p (point x b) := by
  unfold Maps.S
  rw [show vary p (point x b).2 = shift p b from vary_shift p b]
  rfl

set_option maxHeartbeats 10000000 in
run_cmd Lean.Elab.Command.liftCoreM (adapt [`Regular.neutral,
    `Regular.branch,
    `Regular.eventually,
    `Maps.coeffA,
    `Maps.coeffB,
    `Regular.alongRadial])

end copy.FourCycles.Variation
end

end ChamberSourceVariation

namespace ChamberSourceVariation
open FourCycles FourCycles.Variation FourCycles.Restoration Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace copy.FourCycles.Variation

variable {m : Maps} {p : Params} {D : Family} {x b : ℝ}
namespace Regular

variable (h : Regular m p D (point x b)) (hz : D (point x b) = 0)

private lemma endpoint_A : (h.columns hz).first.endpoint =
    Maps.normal m p (point x b) * Maps.first m p (point x b) := by
  unfold Maps.first
  rw [mul_div_cancel₀ _ h.orientation.ne']
  have he : m.run (point x b) 0 = m.sec (point x b) := h.start.self_of_nhds
  simp only [Column.endpoint,columns,path,h.initial,he,one_mul]
  simp only [point,vary_shift]

private lemma endpoint_B : (h.columns hz).second.endpoint =
    Maps.normal m p (point x b) * Maps.second m p (point x b) := by
  unfold Maps.second
  rw [mul_div_cancel₀ _ h.orientation.ne']
  have he : m.run (point x b) 0 = m.sec (point x b) := h.start.self_of_nhds
  simp only [Column.endpoint,columns,path,h.initial,he,zero_mul,add_zero]
  simp only [point,vary_shift]

include h hz in
/-- At a periodic return the moment can be computed from first derivatives
alone. Both endpoint corrections carry a radial-displacement factor. -/
theorem moment (hp : admissible (shift p b)) (hb : Maps.coeffB m p D (point x b) ≠ 0) :
    Maps.S m p (point x b) =
      (Maps.coeffA m p D (point x b) / Maps.coeffB m p D (point x b) - b₀ (shift p b)) / κ (shift p b) := by
  let u := point x b
  let c := h.columns hz
  let w := Maps.weight m p u (m.time u)
  let n := Maps.normal m p u
  let r := fderiv ℝ D u radial
  have hi : c.normal = n := by
    unfold Columns.normal n Maps.normal
    change -wedge ((shift p b).field.eval (m.z (0,point x b))) (m.tangent u) = _
    rw [h.start.self_of_nhds,←vary_shift]
    rfl
  have hm : w*(1+r) = 1 := h.multiplier hz
  have e₁ : c.first.endpoint = n * Maps.first m p u := h.endpoint_A hz
  have e₂ : c.second.endpoint = n * Maps.second m p u := h.endpoint_B hz
  have ha := c.first.integrated hp
  have hd := c.second.integrated hp
  simp only [one_mul,zero_mul,add_zero,zero_add,e₁,e₂] at ha hd
  change w*c.normal*fderiv ℝ D u (adjusted p b) =
    b₀ (shift p b)*c.path.horizontal + κ (shift p b)*(Trajectory.numerator c.path) + (w-1)*(n*Maps.first m p u) at ha
  change w*c.normal*fderiv ℝ D u drift = c.path.horizontal + (w-1)*(n*Maps.second m p u) at hd
  rw [hi] at ha hd
  have hA : w*n*Maps.coeffA m p D u = b₀ (shift p b)*c.path.horizontal + κ (shift p b)*(Trajectory.numerator c.path) := by
    change w*n*(fderiv ℝ D u (adjusted p b) + r*Maps.first m p u) = _
    linear_combination ha + (n*Maps.first m p u)*hm
  have hB : w*n*Maps.coeffB m p D u = c.path.horizontal := by
    change w*n*(fderiv ℝ D u drift + r*Maps.second m p u) = _
    linear_combination hd + (n*Maps.second m p u)*hm
  have hw : 0 < w := Real.exp_pos _
  have hn : 0 < n := h.orientation
  have hk : κ (shift p b) ≠ 0 := (coefficient_neg hp).ne
  have hh : c.path.horizontal ≠ 0 := hB ▸ mul_ne_zero (mul_pos hw hn).ne' hb
  rw [←h.path_S hz]
  change Trajectory.S c.path = (Maps.coeffA m p D u / Maps.coeffB m p D u - _) / _
  rw [←mul_div_mul_left (Maps.coeffA m p D u) (Maps.coeffB m p D u) (mul_pos hw hn).ne',hA,hB,Trajectory.S]
  field_simp
  ring

end Regular
namespace Regular
variable (h : Regular m p D (x,0))
include h
private lemma diff_end :
    DifferentiableAt ℝ (Maps.first m p) (x,0) ∧ DifferentiableAt ℝ (Maps.second m p) (x,0) := by
  have hs := h.chart.differentiableAt (by norm_num)
  have hf := (h.chart.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hv : DifferentiableAt ℝ (fun u : Input => (vary p u.2).field.eval (m.sec u)) (x,0) := by
    simp only [Params.field_eval,vary]
    fun_prop
  have hd : DifferentiableAt ℝ (fun u : Input => dilated (shift p u.2.2) (m.sec u)) (x,0) := by
    simp only [dilated,_root_.FourCycles.Variation.dilated,κ,Params.R,Params.xNull,sel,Poly.eval,B,lam,Params.field_eval,Params.t,shift,wedge,div_eq_mul_inv]
    fun_prop
  have ha : DifferentiableAt ℝ (fun u : Input => adjusted p u.2.2) (x,0) := by
    unfold adjusted _root_.FourCycles.Variation.offset
    fun_prop
  have hw {f g : Input → Plane} (a : DifferentiableAt ℝ f (x,0)) (b : DifferentiableAt ℝ g (x,0)) :
      DifferentiableAt ℝ (fun u => wedge (f u) (g u)) (x,0) :=
    (a.fst.mul b.snd).sub (a.snd.mul b.fst)
  have ht : DifferentiableAt ℝ m.tangent (x,0) := hf.clm_apply (differentiableAt_const radial)
  have hn : DifferentiableAt ℝ (Maps.normal m p) (x,0) := (hw hv ht).neg
  have hi := hn.inv h.orientation.ne'
  constructor
  · exact ((hw hv (hf.clm_apply ha)).add hd).mul hi
  · exact (hw hv (hf.clm_apply (differentiableAt_const drift))).mul hi

private lemma firstD (v : Input) :
    DifferentiableAt ℝ (fun u => fderiv ℝ D u v) (x,0) :=
  ((h.ddisp.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const v)

omit h in
private lemma along {g : Input → ℝ} {β : ℝ → ℝ} (v : Branch D x β)
    (hd : DifferentiableAt ℝ g (x,0)) :
    HasDerivAt (fun y => g (point y (β y))) (deriv (fun y => g (y,0)) x) x := by
  have hr := hd.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x (0:Plane)))
  have ha : deriv (fun y => g (y,0)) x = fderiv ℝ g (x,0) radial := hr.deriv
  rw [ha]
  exact hd.hasFDerivAt.comp_hasDerivAt_of_eq x v.velocity (by simp [v.start])

private lemma coeffs {β : ℝ → ℝ} (v : Branch D x β)
    (hd : deriv (slice D 0) x = 0) (h₂ : iteratedDeriv 2 (slice D 0) x = 0) :
    HasDerivAt (fun y => Maps.coeffA m p D (point y (β y))) (deriv (Da D) x) x ∧
    HasDerivAt (fun y => Maps.coeffB m p D (point y (β y))) (deriv (Db D) x) x := by
  let u := fun y => point y (β y)
  have hx : u x = (x,0) := by simp [u,v.start]
  have hz : fderiv ℝ D (u x) radial = 0 := by
    rw [hx,radial_eq (h.ddisp.differentiableAt (by norm_num)),hd]
  have ha : HasDerivAt (fun y => fderiv ℝ D (u y) change) (deriv (Da D) x) x :=
    along v (h.firstD change)
  have hb : HasDerivAt (fun y => fderiv ℝ D (u y) drift) (deriv (Db D) x) x :=
    along v (h.firstD drift)
  have hr : HasDerivAt (fun y => fderiv ℝ D (u y) radial) 0 x := h.alongRadial v h₂
  have ht : HasDerivAt (fun y => _root_.FourCycles.Variation.offset p (β y)) 0 x := by
    simpa only [mul_zero,zero_div] using! (v.deriv.const_mul 2).div_const (1+p.A)
  have et : _root_.FourCycles.Variation.offset p (β x) = 0 := by simp [_root_.FourCycles.Variation.offset,v.start]
  have he := h.diff_end
  constructor
  · have hh := (ha.sub (ht.mul hb)).add (hr.mul (along v he.1))
    simp only [et,hz,zero_mul,add_zero,sub_zero] at hh
    simpa only [Maps.coeffA,adjusted,map_sub,map_smul,smul_eq_mul,u,point,Pi.add_def,
      Pi.sub_def,Pi.mul_def] using hh
  · have hh := hb.add (hr.mul (along v he.2))
    simpa only [hz,zero_mul,add_zero] using! hh

/-- The ratio slope on the unperturbed section is exactly the first
variation of the moment along a periodic branch times the negative
coefficient κ. No differentiation of moving-endpoint integrals is needed. -/
theorem slope {β : ℝ → ℝ} (v : Branch D x β) (hp : admissible p)
    (hd : deriv (slice D 0) x = 0) (h₂ : iteratedDeriv 2 (slice D 0) x = 0) :
    HasDerivAt (fun y => Maps.S m p (point y (β y))) (deriv (ratio D) x / κ p) x := by
  let u := fun y => point y (β y)
  have hx : u x = (x,0) := by simp [u,v.start]
  have hz : slice D 0 x = 0 := by simpa [v.start] using v.roots.self_of_nhds
  have hn := (h.neutral hp hz hd).1.ne'
  have ha : Maps.coeffA m p D (u x) = Da D x := by
    rw [hx,Maps.coeffA,radial_eq (h.ddisp.differentiableAt (by norm_num)),hd]
    simp [Da,adjusted,_root_.FourCycles.Variation.offset,change]
  have hb : Maps.coeffB m p D (u x) = Db D x := by
    rw [hx,Maps.coeffB,radial_eq (h.ddisp.differentiableAt (by norm_num)),hd]
    simp [Db,drift]
  have hk : κ p ≠ 0 := (coefficient_neg hp).ne
  have eq : shift p (β x) = p := by simp [v.start]
  have ht : DifferentiableAt ℝ (fun y => (y,(0:Plane))) x := by fun_prop
  have dA : DifferentiableAt ℝ (Da D) x := by
    have hh := (h.firstD change).comp x ht
    exact hh
  have dB : DifferentiableAt ℝ (Db D) x := by
    have hh := (h.firstD drift).comp x ht
    exact hh
  have dr : deriv (ratio D) x = (deriv (Da D) x * Db D x - Da D x * deriv (Db D) x) /
      (Db D x)^2 := (dA.hasDerivAt.div dB.hasDerivAt hn).deriv
  obtain ⟨d₁,d₂⟩ := h.coeffs v hd h₂
  have db : Maps.coeffB m p D (u x) ≠ 0 := hb.symm ▸ hn
  have d : HasDerivAt (fun y => Maps.coeffA m p D (u y) / Maps.coeffB m p D (u y)) (deriv (ratio D) x) x := by
    rw [dr,←ha,←hb]
    exact d₁.div d₂ db
  have ds (k : Params → ℝ) (hc : DifferentiableAt ℝ (fun b => k (shift p b)) (β x)) :
      HasDerivAt (fun y => k (shift p (β y))) 0 x := by
    simpa only [mul_zero] using! hc.hasDerivAt.comp x v.deriv
  have d₀ := ds b₀ (by simp only [b₀,lam,Params.t,shift]; fun_prop)
  have dk := ds κ (by simp only [κ,Params.R,Params.xNull,shift]; fun_prop)
  have dm := (d.sub d₀).div dk (by rw [eq]; exact hk)
  have he : (deriv (ratio D) x * κ p) / (κ p)^2 = deriv (ratio D) x / κ p := by field_simp
  simp only [eq,sub_zero,mul_zero,he] at dm
  apply dm.congr_of_eventuallyEq
  have lim : Tendsto u (𝓝 x) (𝓝 (x,0)) := hx ▸ v.velocity.continuousAt.tendsto
  have hv := (continuous_snd.tendsto (x,(0:Plane))).comp lim
  filter_upwards [lim.eventually h.eventually,v.roots,hv.eventually (ChamberSourceVariation.copy.FourCycles.Params.vary_eventually p hp),
    d₂.continuousAt.eventually_ne db] with y hy hr hg hc
  have hj : admissible (shift p (β y)) := by
    change admissible (vary p (0,β y)) at hg
    rwa [vary_shift] at hg
  exact hy.moment hr hj hc

end Regular

set_option maxHeartbeats 10000000 in
run_cmd Lean.Elab.Command.liftCoreM (adapt [`Regular.final_neutral,
    `Regular.final_rate,
    `Regular.speed_bound,
    `Regular.start_eq])

end copy.FourCycles.Variation
end

end ChamberSourceVariation

namespace ChamberSourceVariation
open FourCycles FourCycles.Variation FourCycles.Restoration Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace copy.FourCycles.Variation
variable {p : Params}
theorem mix_pos (hp : 0 < p.A) {y : ℝ} (hy : 0 < y) : 0 < mix p y := by
  unfold mix sel
  split_ifs
  · simp
  · rw [show 1+1/p.A*(y-p.A) = y/p.A by field_simp; ring]
    exact div_pos hy hp

def pole (p : Params) (y : ℝ) := _root_.FourCycles.Variation.pole p y * mix p y
def kernel (p : Params) (y : ℝ) := _root_.FourCycles.Variation.kernel p y * mix p y +
  _root_.FourCycles.Variation.pole p y * sel p

theorem pole_deriv (p : Params) {y : ℝ} (hy : 0 < y) (ha : y ≠ p.A) :
    HasDerivAt (pole p) (kernel p y) y := by
  have hd : HasDerivAt (mix p) (sel p) y := by
    simpa only [mul_one] using! ((((hasDerivAt_id y).sub_const p.A).const_mul (sel p)).const_add 1)
  exact (_root_.FourCycles.Variation.pole_deriv p hy ha).mul hd

theorem kernel_neg (p : Params) (hp : admissible p) {y : ℝ} (hy : 0 < y) (ha : y ≠ p.A) :
    kernel p y < 0 := by
  have hA := hp.1
  have hq := hp.2.1.1
  have hk := sub_pos.mpr hp.2.1.2
  have hv := sq_pos_of_ne_zero (sub_ne_zero.mpr ha)
  by_cases h : p.q ≤ 1/2
  · simp only [kernel,mix,sel,ite_eq_left h,zero_mul,add_zero,mul_zero,mul_one]
    have he : 0 ≤ 1-2*p.q := by linarith
    apply div_neg_of_neg_of_pos _ hv
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (Real.rpow_pos_of_pos hy _)) (by positivity)
  have he : 0 < 2*p.q-1 := by linarith
  have eq : kernel p y =
      - y^(1-2*p.q) * ((2*p.q-1)*y+2*(1-p.q)*p.A) / (p.A*(y-p.A)^2) := by
    simp only [kernel,mix,sel,ite_eq_right h,_root_.FourCycles.Variation.kernel,_root_.FourCycles.Variation.pole]
    rw [show 1-2*p.q = 1+(-2*p.q) by ring,Real.rpow_add hy,Real.rpow_one]
    field_simp
    ring
  rw [eq]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (Real.rpow_pos_of_pos hy _)) (by positivity)) (mul_pos hA hv)

private lemma gain {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t)
    (hp : ∀ t ∈ Ioo a b, 0 < g t) : f a < f b := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b) hc _ (left_mem_Icc.mpr hab.le)
    (right_mem_Icc.mpr hab.le) hab
  rw [interior_Icc]
  exact fun t ht => (hd t ht).deriv.symm ▸ hp t ht

structure Stroke (p : Params) (σ : ℝ) where
  c : ℝ
  pos : 0 < c
  side : σ = 1 ∨ σ = -1
  Y : ℝ → ℝ
  Q : ℝ → ℝ
  N : ℝ → ℝ
  H : ℝ → ℝ
  ycont : ContinuousOn Y (Icc 0 1)
  qcont : ContinuousOn Q (Icc 0 1)
  ncont : ContinuousOn N (Icc 0 1)
  hcont : ContinuousOn H (Icc 0 1)
  upper : ∀ t ∈ Icc 0 1, 0 < Y t
  starts : Y 0 = p.A
  ends : Y 1 = p.A
  outside : ∀ t ∈ Ioo 0 1, 0 < σ * (Y t - p.A)
  ordinate : ∀ t ∈ Ioo 0 1, HasDerivAt (fun s => (Y s-p.A)^2)
    (-Q t / (t+c) * (2*Y t/(1+Y t))) t
  num : ∀ t ∈ Ioo 0 1, HasDerivAt N (σ * pole p (Y t)) t
  den : ∀ t ∈ Ioo 0 1, HasDerivAt H (σ * base p (Y t)) t

namespace Stroke

variable {p : Params} {σ : ℝ} (w : Stroke p σ)

structure Nested (i o : Stroke p σ) (s : ℝ) : Prop where
  duration : o.c ≤ i.c
  out : ∀ t ∈ Icc 0 1, ∀ v ∈ Icc 0 1, t ≤ s → i.Y v = o.Y t → o.Q t ≤ 0 ∧ o.Q t < i.Q v
  back : ∀ t ∈ Icc 0 1, ∀ v ∈ Icc 0 1, s ≤ t → i.Y v = o.Y t → 0 ≤ o.Q t ∧ i.Q v < o.Q t

set_option maxHeartbeats 10000000 in
run_cmd Lean.Elab.Command.liftCoreM (adapt [`Stroke.numerator,
    `Stroke.denominator])
theorem positive (hp : admissible p) : 0 < w.numerator ∧ 0 < w.denominator := by
  have hs (t : ℝ) (ht : t ∈ Ioo 0 1) :
      0 < σ * pole p (w.Y t) ∧ 0 < σ * base p (w.Y t) := by
    have hz := w.outside t ht
    have hy := w.upper t (Ioo_subset_Icc_self ht)
    have ha : w.Y t ≠ p.A := by intro he; simp [he] at hz
    have hi := primitive_sign p hp.1 hp.2.1.1 hy ha
    have hd : 0 < σ * p.h (w.Y t) := by
      unfold Params.h
      rw [←mul_div_assoc,←mul_assoc]
      exact div_pos (mul_pos hz (by linarith)) hy
    constructor
    · unfold pole
      rw [←mul_assoc]
      apply mul_pos _ (mix_pos hp.1 hy)
      unfold _root_.FourCycles.Variation.pole
      rw [mul_comm,div_mul_eq_mul_div, mul_div_assoc]
      exact mul_pos (Real.rpow_pos_of_pos hy _) ((div_pos_iff).mpr (mul_pos_iff.mp hz))
    · unfold base scale
      rw [←mul_div_assoc]
      apply div_pos _ (Real.rpow_pos_of_pos hy _)
      rcases mul_pos_iff.mp hd with h|h
      · exact mul_pos h.1 (pos_of_mul_pos_right hi h.2.le)
      · exact mul_pos_of_neg_of_neg h.1 (neg_of_mul_pos_right hi h.2.le)
  exact ⟨sub_pos.mpr (gain zero_lt_one w.ncont w.num (fun t ht => (hs t ht).1)),
    sub_pos.mpr (gain zero_lt_one w.hcont w.den (fun t ht => (hs t ht).2))⟩


end Stroke
set_option maxHeartbeats 10000000 in
run_cmd Lean.Elab.Command.liftCoreM (adapt [`Stroke.Nested.order,
    `Stroke.Nested.improves,
    `Stroke.improvement_rate])

namespace Wing
variable {σ : ℝ} (w : Wing p σ)
def n (t : ℝ) := w.W t * w.Y t * (1+w.Y t)*mix p (w.Y t)
def N (t : ℝ) := (-σ / w.span) * (∫ s in w.a..t, n w s)
theorem nc : ContinuousOn (n w) (Icc w.a w.b) :=
  w.nc.mul (continuousOn_const.add (continuousOn_const.mul (w.yc.sub continuousOn_const)))

private lemma integral_deriv {a b t : ℝ} {f : ℝ → ℝ} (hc : ContinuousOn f (Icc a b))
    (ht : t ∈ Ioo a b) : HasDerivAt (fun y => ∫ s in a..y, f s) (f t) t := by
  apply intervalIntegral.integral_hasDerivAt_right
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1.le]
    exact hc.mono (Icc_subset_Icc_right ht.2.le)
  · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hc.mono Ioo_subset_Icc_self) t ht
  · exact hc.continuousAt (Icc_mem_nhds ht.1 ht.2)

theorem numerator_rate (u : ℝ) (hu : u ∈ Ioo 0 1) :
    HasDerivAt (N w ∘ w.time) (σ*pole p (w.Y (w.time u))) u := by
  have ht : w.time u ∈ Ioo w.a w.b := w.inverse.interior hu
  have hx := Ioo_subset_Icc_self ht
  have hn := (integral_deriv (nc w) ht).const_mul (-σ / w.span)
  have hy := w.upper _ hx
  have hp := right_ne_zero_of_mul (w.outside _ ht).ne'
  have hw := w.positive _ hx
  have hs := w.span_pos
  have he : scale p (w.Y (w.time u)) * w.Y (w.time u)^(1-2*p.q) = w.Y (w.time u)^2 := by
    rw [scale,←Real.rpow_add hy,show 1+2*p.q+(1-2*p.q) = 2 by ring,Real.rpow_two]
  have hl : 0 < scale p (w.Y (w.time u)) := Real.rpow_pos_of_pos hy _
  convert! hn.comp u (w.time_rate hu) using 1
  unfold pole _root_.FourCycles.Variation.pole _root_.FourCycles.Variation.Wing.V Params.h n
  field_simp
  linear_combination (σ * mix p (w.Y (w.time u))) * he


end Wing
set_option maxHeartbeats 10000000 in
run_cmd Lean.Elab.Command.liftCoreM (adapt [`Wings.falling_of_le,
    `Wings.Nested.decrease,
    `Passages.order,
    `Passages.falling_under])

end copy.FourCycles.Variation
end

end ChamberSourceVariation

namespace ChamberSourceVariation
open FourCycles FourCycles.Variation FourCycles.Restoration Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace copy.FourCycles.Variation
private lemma grows {f : ℝ → ℝ} {x d : ℝ} (df : HasDerivAt f d x) (hd : 0 < d) :
    ∀ᶠ y in 𝓝[>] x, f x < f y := by
  have ht := eventually_nhdsWithin_sign_eq_of_deriv_pos (f := fun y => f y-f x)
    ((df.sub_const (f x)).deriv.symm ▸ hd) (by simp)
  filter_upwards [ht.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hy'
  rw [sign_pos (sub_pos.mpr (show x < y from hy')),sign_eq_one_iff] at hy
  exact sub_pos.mp hy

private lemma small {f g : ℝ → ℝ} {x K : ℝ} (df : HasDerivAt f 0 x)
    (h : ∀ᶠ y in 𝓝 x, |g y-g x| ≤ K*|f y-f x|) : HasDerivAt g 0 x := by
  rw [hasDerivAt_iff_isLittleO] at df ⊢
  simp only [smul_zero,sub_zero] at df ⊢
  apply Asymptotics.IsBigO.trans_isLittleO _ df
  apply Asymptotics.IsBigO.of_bound K
  simpa only [Real.norm_eq_abs] using h

variable {p : Params} {x : ℝ}
variable {m : Maps} {D : Family} {t : ℝ} {β : ℝ → ℝ}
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

structure Outward (r : Regular m p D (point x 0)) (hz : D (point x 0) = 0)
    (β τ : ℝ → ℝ) : Prop where
  base : Passages (r.path hz) (τ x)
  tangent : 0 < (m.tangent (point x 0)).1
  nested : ∀ᶠ y in 𝓝[>] x, ∀ (k : Regular m p D (point y (β y))) (h₀ : D (point y (β y)) = 0),
    Passages (k.path h₀) (τ y) ∧ Nonempty (Turns (k.path h₀) (τ y)) ∧ Faster (r.path hz) (k.path h₀)

set_option maxHeartbeats 10000000 in
run_cmd Lean.Elab.Command.liftCoreM (adapt [`Regular.outward,
    `Regular.ordered,
    `Ascending.order_at])
theorem Outward.falling {r : Regular m p D (point x 0)} {hz : D (point x 0) = 0}
    {τ : ℝ → ℝ} (u : Outward r hz β τ) (v : Branch D x β) (hp : admissible p)
    (hslope : ChamberInterior.cap p) (hd : deriv (slice D 0) x = 0) (h₂ : iteratedDeriv 2 (slice D 0) x = 0) :
    deriv (fun y => Maps.S m p (point y (β y))) x < 0 := by
  have e : Regular m p D (x,0) := r
  have dw := e.slope v hp hd h₂
  have df := e.final_rate v hd h₂
  have hm := r.final_neutral hz hd
  obtain ⟨B,hB,hbound⟩ := r.speed_bound
  obtain ⟨a,ha,hgain⟩ := r.initial_gain hz u.base hp v u.tangent
  let h := r.path hz
  let W := fun y => h.w (τ x) / (1 + a*(y-x)*(ChamberInterior.Flight.duration u.base)/B)
  let w := fun y => Maps.weight m p (point y (β y)) (τ y)
  have ht := ChamberInterior.Flight.duration_pos u.base (basic hp)
  have hw := h.positive _ (Ioo_subset_Icc_self u.base.cross)
  have dW : HasDerivAt W (-(h.w (τ x)*(a*(ChamberInterior.Flight.duration u.base)/B))) x := by
    have dh := (((((hasDerivAt_id x).sub_const x).const_mul a).mul_const (ChamberInterior.Flight.duration u.base)).div_const B).const_add 1
    have hh := (hasDerivAt_const x (h.w (τ x))).div dh (by simp)
    simpa only [id_eq,sub_self,mul_zero,zero_mul,zero_div,add_zero,one_pow,mul_one,
      zero_sub,div_one] using! hh
  have hs : Maps.finalWeight m p (point x (β x)) = 1 := by rw [v.start];exact hm
  let G := fun y => Maps.finalWeight m p (point y (β y)) * W y
  have dG : HasDerivAt G (-(h.w (τ x)*(a*(ChamberInterior.Flight.duration u.base)/B))) x := by
    simpa only [zero_mul,zero_add,hs,one_mul] using! df.mul dW
  rw [dw.deriv]
  apply Passages.falling_under u.base (w := w) hp hm dw dG (neg_neg_of_pos (mul_pos hw (div_pos (mul_pos ha ht) hB))) df
  · rw [v.start,r.path_S hz]
  · simp [G,W,h,hs]
  · rw [v.start]
    exact hm
  have hv := v.at_zero.mono_left (nhdsWithin_le_nhds (s := Ioi x))
  have hp' := ((continuous_snd.tendsto (point x 0)).comp hv).eventually (ChamberSourceVariation.copy.FourCycles.Params.vary_eventually p hp)
  filter_upwards [hv.eventually r.eventually,v.roots.filter_mono nhdsWithin_le_nhds,hp',u.nested,
    hv.eventually hbound,hgain,self_mem_nhdsWithin] with y k he hb hk hbound hgain hxy
  obtain ⟨hs,hc,hf⟩ := hk k he
  change admissible (vary p (0,β y)) at hb
  rw [vary_shift] at hb
  refine ⟨β y,k.path he,τ y,hb,hs,hc,hf,(k.path_S he).symm,rfl,rfl,?_⟩
  have heq := ChamberInterior.Flight.quantitative hs (basic hp) u.base hslope hm (mul_pos ha (sub_pos.mpr hxy)) hB (hgain k he hs.starts) hbound
  rw [mul_div_assoc] at heq
  exact heq

namespace Regular
variable {n : Maps} {y : ℝ} (r : Regular m p D (point x 0)) {hz : D (point x 0) = 0}
theorem ratio_order {s : Regular n p D (point y 0)} {hw : D (point y 0) = 0}
    (hp : admissible p) (hf : ChamberInterior.cap p) (hu : Ascending (r.path hz)) (hv : Ascending (s.path hw))
    (he : (r.path hz).x 0 < (s.path hw).x 0)
    (hx : deriv (slice D 0) x = 0) (hy : deriv (slice D 0) y = 0) : ratio D x < ratio D y := by
  obtain ⟨a,b,h₁,h₂,⟨ht⟩,hh⟩ := r.ordered hp hu hv he
  have h₀ : admissible (shift p 0) := by simpa using hp
  have hd := Passages.order h₁ h₂ h₀ h₀ hp ht hh (r.final_neutral hz hx) (s.final_neutral hw hy)
    (ChamberInterior.Flight.same_order h₁ h₂ (basic hp) hf (r.final_neutral hz hx) (s.final_neutral hw hy) he).le
  rw [r.path_S,s.path_S] at hd
  have rr : Regular m p D (x,0) := r
  have ss : Regular n p D (y,0) := s
  rw [(rr.neutral hp hz hx).2,(ss.neutral hp hw hy).2]
  exact add_lt_add_right (mul_lt_mul_of_neg_left hd (coefficient_neg hp)) _

/-- Strictly positive slope at all contacts of order at least three. -/
theorem ratio_derivative (hp : admissible p) (hf : ChamberInterior.cap p) (hu : Ascending (r.path hz))
    (hsec : ∀ᶠ v in 𝓝 (x,(0:ℝ)), (m.sec (point v.1 v.2)).2 = p.A)
    (hd : deriv (slice D 0) x = 0) (h₂ : iteratedDeriv 2 (slice D 0) x = 0) :
    0 < deriv (ratio D) x := by
  have w : Regular m p D (x,0) := r
  obtain ⟨β,v⟩ := w.branch hp hz hd
  have hv : Tendsto (fun y => (y,β y)) (𝓝 x) (𝓝 (x,0)) := by
    simpa [v.start] using (continuousAt_id.prodMk v.deriv.continuousAt).tendsto
  obtain ⟨τ,hτ⟩ := r.outward v hp hu (hv.eventually hsec)
  have h := hτ.falling v hp hf hd h₂
  rw [(w.slope v hp hd h₂).deriv] at h
  simpa using (div_lt_iff_of_neg (coefficient_neg hp)).mp h

end Regular

/-- A single minimal upper return on the ascending section, allowing
the horizontal coordinate to be any smooth outward parameter. -/
structure OnSection (p : Params) (D : Family) (x : ℝ) where
  maps : Maps
  regular : Regular maps p D (point x 0)
  root : D (point x 0) = 0
  ascending : Ascending (regular.path root)
  horizontal : ∀ᶠ v in 𝓝 (x,(0:ℝ)), (maps.sec (point v.1 v.2)).2 = p.A

def OnSection.path {p : Params} {D : Family} {x : ℝ} (u : OnSection p D x) := u.regular.path u.root


end copy.FourCycles.Variation
end

end ChamberSourceVariation

namespace ChamberSourceVariation
open FourCycles FourCycles.Variation FourCycles.Restoration Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace copy.FourCycles.Variation

variable {p : Params} {D : Family} {x : ℝ}
structure Germ (p : Params) (D : Family) (x : ℝ) where
  sec : Input → Plane
  time : Input → ℝ
  pos : 0 < time (point x 0)
  root : D (point x 0) = 0
  disp : ContDiffAt ℝ 2 D (point x 0)
  section_smooth : ContDiffAt ℝ 2 sec (point x 0)
  time_smooth : ContDiffAt ℝ 1 time (point x 0)
  orientation : wedge (p.field.eval (sec (point x 0))) (fderiv ℝ sec (point x 0) radial) < 0
  returns : ∀ᶠ u in 𝓝 (point x 0), ∃ z : ℝ → Plane, z 0 = sec u ∧ z (time u) = sec (next D u) ∧
    ∀ t ∈ Icc 0 (time u), HasDerivAt z ((vary p u.2).field.eval (z t)) t
  upper : 0 < (sec (point x 0)).2
  off : admissible p → (sec (point x 0)).2 ≠ p.A
  first : ∀ z : ℝ → Plane, z 0 = sec (point x 0) →
    (∀ t ∈ Icc 0 (time (point x 0)), HasDerivAt z (p.field.eval (z t)) t) →
    ∀ t ∈ Ioo 0 (time (point x 0)), z t ≠ z 0

namespace Germ

variable (v : Germ p D x)

def T := v.time (point x 0)
def start := v.sec (point x 0)

structure Window (v : Germ p D x) (L : Loop p.field) where
  flow : ℝ × Input → Plane
  period : L.T = v.T
  begins : L.z 0 = v.start
  δ : ℝ
  pos : 0 < δ
  agrees : ∀ t ∈ Icc 0 (3*v.T), flow (t,point x 0) = L.z t
  smooth : ∀ t ∈ Icc 0 (3*v.T), ContDiffAt ℝ 2 flow (t,point x 0)
  ode : ∀ᶠ u in 𝓝 (point x 0), flow (0,u) = v.sec u ∧ ∀ t ∈ Ioo (-δ) (3*v.T+δ),
    HasDerivAt (fun s => flow (s,u)) ((vary p u.2).field.eval (flow (t,u))) t

namespace Window
variable {v : Germ p D x} {L : Loop p.field}
structure Crossing (w : Window v L) where
  s : ℝ
  positive : 0 < s
  before : s < v.T
  moves : 0 < (p.field.eval (L.z s)).2
  τ : Input → ℝ
  time_eq : τ (point x 0) = s
  smooth : ContDiffAt ℝ 2 τ (point x 0)
  hits : ∀ᶠ u in 𝓝 (point x 0), (w.flow (τ u,u)).2 = p.A

end Window
end Germ
theorem off_mark {m : Plane} (hp : admissible p) (hm : p.field.eval m = 0) :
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
  have hh := coefficient_neg hp
  simp [κ,hr] at hh

set_option maxHeartbeats 10000000 in
run_cmd Lean.Elab.Command.liftCoreM (adapt [`Germ.transfer,
    `ray_germ_at])
variable {a : Plane → Plane}
theorem ray_derivatives (hp : admissible p) (hcap : ChamberInterior.cap p) (ha : AnalyticAt ℝ a 0) (hy : 0 < (a 0).2)
    (he : p.field.eval (a 0) = 0) (h : Confinement.HasRay p.field (a 0) x)
    (hz : slice (ray p a) 0 x = 0) (hd : deriv (slice (ray p a) 0) x = 0) :
    0 < Db (ray p a) x ∧
      (iteratedDeriv 2 (slice (ray p a) 0) x = 0 → 0 < deriv (ratio (ray p a)) x) := by
  obtain ⟨g,_⟩ := ray_germ_at ha hy he h hz
  obtain ⟨u,_⟩ := g.transfer hp
  have w : Regular u.maps p (ray p a) (x,0) := u.regular
  exact ⟨(w.neutral hp hz hd).1,u.regular.ratio_derivative hp hcap u.ascending u.horizontal hd⟩

/-- Strict comparison between two neutral ray returns. Regularity of
the intervening launches need not be postulated. -/
theorem ray_order {y : ℝ} (hp : admissible p) (hcap : ChamberInterior.cap p) (ha : AnalyticAt ℝ a 0) (hy : 0 < (a 0).2)
    (he : p.field.eval (a 0) = 0) (h : Confinement.HasRay p.field (a 0) x) (k : Confinement.HasRay p.field (a 0) y)
    (hz : slice (ray p a) 0 x = 0) (hd : deriv (slice (ray p a) 0) x = 0)
    (hz' : slice (ray p a) 0 y = 0) (hd' : deriv (slice (ray p a) 0) y = 0) (hxy : x < y) :
    ratio (ray p a) x < ratio (ray p a) y := by
  obtain ⟨f,hf⟩ := ray_germ_at ha hy he h hz
  obtain ⟨g,hg⟩ := ray_germ_at ha hy he k hz'
  obtain ⟨u,s,h₁,h₂⟩ := f.transfer hp
  obtain ⟨v,t,h₃,h₄⟩ := g.transfer hp
  have h₅ : u.path.y s = v.path.y t := by simp [Trajectory.y,h₂,h₄,hf,hg,launch]
  have h₆ : u.path.x s < v.path.x t := by simpa [Trajectory.x,h₂,h₄,hf,hg,launch] using hxy
  have h₇ : 0 < u.path.Q s := by
    rw [Trajectory.Q,h₂,hf,shift_zero]
    exact launch_positive he hy h.pos
  have he := Ascending.order_at u.ascending v.ascending hp h₁ h₃ h₅ h₇ h₆
  exact u.regular.ratio_order hp hcap u.ascending v.ascending he hd hd'


end copy.FourCycles.Variation
end

end ChamberSourceVariation

namespace ChamberSourceVariation
open Set Filter FourCycles FourCycles.Saddle FourCycles.One
open scoped Topology
noncomputable section

variable {p : Params}

theorem left_cap (hp : admissible p) (hb : 0 < p.β)
    (hu : 2*p.p < 1+p.k) (hv : p.θ < p.β*p.f p.p) : ChamberInterior.cap p := by
  intro y hy
  have hq := hp.2.1.1
  have ha := hp.1
  have hα : p.α < 0 := hp.2.2
  have hk : 0 < p.k := sub_pos.mpr hp.2.1.2
  have hz : z y < p.p := z_order hy.1 hy.2
  have hfy : p.f p.p < p.f (z y) := by
    apply div_lt_div_of_pos_right _ hk
    linarith only [mul_pos (sub_pos.mpr hz) (show 0 < 1+p.k-p.p-z y by linarith only [hu,hz])]
  have hy' := hy.1
  have hs := S_pos p hy'
  have hd : 0 < Sd p y := div_pos (mul_pos hk hs) hy'
  have he : Jd p y = Sd p y * p.f (z y) := by
    unfold Jd Sd Params.f z
    field_simp
    unfold Params.k
    ring
  have hn : poleD p y < 0 := by
    unfold poleD
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hs) (by positivity))
      (mul_pos hy' (sq_pos_of_neg (sub_neg.mpr hy.2)))
  have hr : 0 < regularD p y := by
    rw [regularD,he]
    linarith only [mul_lt_mul_of_pos_right (hv.trans (mul_lt_mul_of_pos_left hfy hb)) hd,
      mul_pos_of_neg_of_neg hα hn]
  exact (add_lt_of_neg_right p.γ (div_neg_of_pos_of_neg hr (heightD_left p hy' hy.2))).trans
    (p.gamma_lt_quarter (ChamberInterior.saddleRange (basic hp)).2.2.2)

theorem source_cap (hp : admissible p) {b : Positive.Profile} (h : Positive.Represents p b)
    (hd : 0 < b.d) (hc : b.cutoff^2 < b.S)
    (hs : SourceDomain p b ∨ p.A < index p) : ChamberInterior.cap p := by
  have hq : 0 < p.q := hp.2.1.1
  have hk : 0 < p.k := sub_pos.mpr hp.2.1.2
  have hA := hp.1
  have h₁ : 0 < 1+p.A := by linarith
  have hm : 0 < index p := div_pos hk hq
  have hS : 1 < b.S := by rw [cutoff_eq h] at hc; nlinarith only [hc,hm]
  have hβ := beta_pos h hS
  have hθ : p.θ < 0 := by linarith only [h.u_eq,b.u_pos]
  have hρ : p.A < b.ρ := by unfold Positive.Profile.d at hd;rw [h.A] at hd;linarith only [hd]
  have he : index p*p.q = p.k := div_mul_cancel₀ _ hq.ne'
  have hep : p.p*(1+p.A) = p.A := div_mul_cancel₀ _ h₁.ne'
  have hkq : p.k+p.q = 1 := by unfold Params.k; ring
  have hu : p.A < 1+2*index p := by
    rcases hs with h|h
    · refine h.radius.trans ?_
      unfold largeRadius
      rw [div_lt_iff₀ (by positivity)]
      nlinarith only [hm]
    · linarith
  have hu' : 2*p.p < 1+p.k := by
    apply lt_of_mul_lt_mul_right _ h₁.le
    linarith only [mul_lt_mul_of_pos_right hu hq,he,hep,hkq,congrArg (·*p.A) hkq]
  apply left_cap hp hβ hu'
  rcases le_total p.p p.k with hk'|hk'
  · have hf : 0 ≤ p.f p.p :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr (z_mem hA).2.le) (sub_nonneg.mpr hk')) hk.le
    exact hθ.trans_le (mul_nonneg hβ.le hf)
  rcases hk'.eq_or_lt with he'|hk'
  · simp [Params.f,←he',hθ]
  have hlg : index p < p.A := by
    apply lt_of_mul_lt_mul_right _ hq.le
    linarith only [mul_lt_mul_of_pos_right hk' h₁,he,hep,congrArg (·*p.A) hkq]
  have hl : 0 < level p := div_pos (mul_pos (sub_pos.mpr (z_mem hA).2) (sub_pos.mpr hk')) hk
  have hL : level p = -p.f p.p := by unfold level Params.f; ring
  have pr := (hs.resolve_right hlg.not_gt).product hlg
  have hg : (1+b.ρ)*(b.S-1)/(1+p.A) < b.ρ*b.S/p.A-1 := by
    rw [show b.ρ*b.S/p.A-1 = (b.ρ*b.S-p.A)/p.A by field_simp]
    apply (div_lt_div_iff₀ h₁ hA).mpr
    linarith only [mul_pos (sub_pos.mpr hρ) (add_pos b.S_pos hA)]
  have hx := (lt_div_iff₀ hl).mp (hg.trans (by linarith only [pr] : b.ρ*b.S/p.A-1 < 1/level p))
  have hbe : b.u*((1+b.ρ)*(b.S-1)/(1+p.A)) = p.β := by
    rw [←mul_div_assoc,div_eq_iff h₁.ne']
    linarith only [beta_eq h]
  have hy := mul_lt_mul_of_pos_left hx b.u_pos
  rw [←mul_assoc,hbe,hL,mul_one,h.u_eq] at hy
  linarith only [hy]

theorem physical_cap (hp : admissible p)
    (hreg : 1+4*p.k*p.C < 0 ∨ (p.θ < 0 ∧ 0 ≤ p.β))
    {Γ : Orbit} {P : ℝ → ℝ} {r : ℝ}
    (hg : Γ ⊆ upperHalfPlane) (hr : ReturnAt p.field Γ P r) (hm : 1 ≤ deriv P r) :
    ChamberInterior.cap p := by
  have hq := hp.2.1.1
  have hk : 0 < p.k := sub_pos.mpr hp.2.1.2
  have hA := hp.1
  have hα : p.α < 0 := hp.2.2
  have hd := ChamberInterior.saddleRange (basic hp)
  obtain ⟨b,h⟩ : ∃ b : Positive.Profile, Positive.Represents p b := by
    rcases hreg with h | ⟨h,hb⟩
    · obtain ⟨b,h,_⟩ := ChamberInputs.positive_one_profile hd hq hk h hg hr hm
      exact ⟨b,h⟩
    refine represented hA hq hk h ?_
    unfold Positive.correction
    linarith only [mul_neg_of_neg_of_pos h hA, mul_nonneg hb hA.le, hα]
  have hs : 0 < b.d := by
    have hf := mul_neg_of_pos_of_neg (show 0 < 1+p.A by linarith only [hp.1]) hα
    rw [h.shift_eq] at hf
    exact pos_of_mul_neg_right (neg_of_mul_neg_left hf (add_pos hp.1 b.S_pos).le)
      (neg_nonpos.mpr b.u_pos.le)
  obtain ⟨hc,_,hv|hv⟩ := ChamberInputs.positive_source_domain hd h hs hg hr hm
  · exact source_cap hp h hs hc (.inl hv)
  have hρ : p.A < b.ρ := by unfold Positive.Profile.d at hs;rw [h.A] at hs;linarith only [hs]
  exact source_cap hp h hs hc (.inr (hρ.trans hv.2.2.2))


end

end ChamberSourceVariation

namespace ChamberSourceVariation
open Set Filter FourCycles FourCycles.Variation FourCycles.Restoration
open scoped Topology
noncomputable section
variable {p : Params} {x : ℝ} {a : Plane → Plane}

/-- Actual affine two-parameter family, with the modified e velocity.
The first parameter varies in the stated normalized direction. The
second parameter changes only the horizontal constant. -/
def affine (p : Params) (ab : Plane) : Params :=
  ⟨p.q,p.C,p.A+ab.1*p.direction.A,
    p.e+ab.1*(p.direction.e+max (2*p.q-1) 0 * p.R p.A / p.A^2),
    p.j+ab.1*p.direction.j+ab.2⟩
def ray (p : Params) (a : Plane → Plane) (u : Input) :=
  Confinement.delta (affine p u.2).field (a u.2) u.1

private abbrev curved := copy.FourCycles.Variation.ray

@[simp] theorem affine_zero (p : Params) : affine p 0 = p := by simp [affine]
theorem affine_small (p : Params) (hq : p.q ≤ 1/2) : affine p = p.vary := by
  funext v
  have hb : max (2*p.q-1) 0 = 0 := max_eq_right (by linarith only [hq])
  simp [affine,hb,Params.vary]

private theorem agreement (p : Params) (ab : Plane) (h : ab.1 = 0 ∨ ab.2 = 0) :
    affine p ab = vary p ab := by
  rcases h with h|h
  · simp [affine,vary,h]
  · simp [affine,vary,h,added_eq]

private theorem base_eq : slice (ray p a) 0 = slice (curved p a) 0 := by
  funext y
  change Confinement.delta (affine p 0).field (a 0) y = Confinement.delta (vary p 0).field (a 0) y
  rw [agreement _ _ (.inl rfl)]

private theorem smooth {F : Plane → Params} (ha : AnalyticAt ℝ a 0) (he : p.field.eval (a 0) = 0)
    (h : Confinement.HasRay p.field (a 0) x) (hF : F 0 = p)
    (hc : ContDiff ℝ 2 (fun u : Input => Flow.coefficients (F u.2).field)) :
    ContDiffAt ℝ 2 (fun u : Input => Confinement.delta (F u.2).field (a u.2) u.1) (x,0) := by
  let data := fun u : Input => ((Flow.coefficients (F u.2).field,a u.2),u.1)
  have hz : data (x,0) = ((Flow.coefficients p.field,a 0),x) := by simp [data,hF]
  have hh : ContDiffAt ℝ 2 data (x,0) :=
    (hc.contDiffAt.prodMk (ha.contDiffAt.comp (x,0) contDiffAt_snd)).prodMk contDiffAt_fst
  have hh' := (h.family he).1
  rw [←hz] at hh'
  exact hh'.contDiffAt.comp (x,0) hh

private theorem same_axis {D E : Family} (hD : DifferentiableAt ℝ D (x,0))
    (hE : DifferentiableAt ℝ E (x,0)) (v : Plane)
    (he : ∀ t : ℝ, D (x,t • v) = E (x,t • v)) :
    fderiv ℝ D (x,0) (0,v) = fderiv ℝ E (x,0) (0,v) := by
  have hd : HasDerivAt (fun t : ℝ => (x,t • v)) (0,v) 0 := by
    simpa using! (hasDerivAt_const (0:ℝ) x).prodMk ((hasDerivAt_id 0).smul_const v)
  have h₁ := hD.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)
  have h₂ := hE.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)
  exact h₁.unique (h₂.congr_of_eventuallyEq (Eventually.of_forall he))

private theorem transfer (ha : AnalyticAt ℝ a 0) (he : p.field.eval (a 0) = 0)
    (h : Confinement.HasRay p.field (a 0) x) :
    Db (ray p a) x = Db (curved p a) x ∧ ratio (ray p a) x = ratio (curved p a) x ∧
    deriv (ratio (ray p a)) x = deriv (ratio (curved p a)) x := by
  have hD : ContDiffAt ℝ 2 (ray p a) (x,0) := by
    apply smooth ha he h (affine_zero _)
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [Flow.coefficients,affine,Params.field] <;> fun_prop
  have hE : ContDiffAt ℝ 2 (curved p a) (x,0) :=
    smooth ha he h (copy.FourCycles.Params.vary_zero _) (copy.FourCycles.Variation.vary_smooth p)
  have hc : ContinuousAt (fun y => (y,(0:Plane))) x := continuousAt_id.prodMk continuousAt_const
  have hf : ∀ᶠ y in 𝓝 x, Db (ray p a) y = Db (curved p a) y ∧ ratio (ray p a) y = ratio (curved p a) y := by
    filter_upwards [hc.eventually (hD.eventually (by simp)),hc.eventually (hE.eventually (by simp))]
      with y hy hz
    have test (v : Plane) (hv : v.1 = 0 ∨ v.2 = 0) :
        fderiv ℝ (ray p a) (y,0) (0,v) = fderiv ℝ (curved p a) (y,0) (0,v) := by
      apply same_axis (hy.differentiableAt (by norm_num)) (hz.differentiableAt (by norm_num))
      intro t
      have hv' : (t • v).1 = 0 ∨ (t • v).2 = 0 := by
        rcases hv with ha|ha
        · left; simp [ha]
        · right; simp [ha]
      change Confinement.delta (affine p (t • v)).field (a (t • v)) y =
        Confinement.delta (vary p (t • v)).field (a (t • v)) y
      rw [agreement _ _ hv']
    have h₁ : Da (ray p a) y = Da (curved p a) y := test (1,0) (.inr rfl)
    have h₂ : Db (ray p a) y = Db (curved p a) y := test (0,1) (.inl rfl)
    exact ⟨h₂,congrArg₂ (· / ·) h₁ h₂⟩
  have ee : ratio (ray p a) =ᶠ[𝓝 x] ratio (curved p a) := hf.mono (fun _ h => h.2)
  exact ⟨hf.self_of_nhds.1,hf.self_of_nhds.2,ee.deriv_eq⟩

private theorem cap_of_neutral (hp : admissible p) (hreg : 1+4*p.k*p.C < 0 ∨ (p.θ < 0 ∧ 0 ≤ p.β))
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
  apply physical_cap hp hreg _ hP hmul
  obtain ⟨z,hte,hn,⟨T,hT,hper⟩,e⟩ := hP.periodic
  let L : Loop p.field := ⟨z,hte,hn,T,hT,hper⟩
  have hk := (show launch (a 0) x ∈ Γ ∩ markRay (a 0) from hi.symm ▸ mem_singleton _).1
  rw [←e] at hk ⊢
  obtain ⟨s,hs⟩ := hk
  have hpos : 0 < (L.z s).2 := by simpa [L,hs,launch] using hy
  obtain ⟨d⟩ := Saddle.arcs_of_positive (ChamberInterior.saddleRange (basic hp)) L ⟨s,hpos⟩
  rintro _ ⟨u,rfl⟩
  exact d.pos u

theorem ray_derivatives (hA : 0 < p.A) (hq : 0 < p.q) (hQ : p.q < 1) (hα : p.α < 0)
    (hreg : 1+4*p.k*p.C < 0 ∨ (p.θ < 0 ∧ 0 ≤ p.β))
    (ha : AnalyticAt ℝ a 0) (hy : 0 < (a 0).2) (he : p.field.eval (a 0) = 0)
    (h : Confinement.HasRay p.field (a 0) x)
    (hz : slice (ray p a) 0 x = 0) (hd : deriv (slice (ray p a) 0) x = 0) :
    0 < Db (ray p a) x ∧
      (iteratedDeriv 2 (slice (ray p a) 0) x = 0 → 0 < deriv (ratio (ray p a)) x) := by
  have hp : admissible p := ⟨hA,⟨hq,hQ⟩,hα⟩
  have hcap := cap_of_neutral hp hreg he hy h hz hd
  obtain ⟨hb,_,hc⟩ := transfer ha he h
  rw [base_eq] at hz hd ⊢
  rw [hb,hc]
  exact copy.FourCycles.Variation.ray_derivatives hp hcap ha hy he h hz hd

theorem ray_order {y : ℝ} (hA : 0 < p.A) (hq : 0 < p.q) (hQ : p.q < 1) (hα : p.α < 0)
    (hreg : 1+4*p.k*p.C < 0 ∨ (p.θ < 0 ∧ 0 ≤ p.β))
    (ha : AnalyticAt ℝ a 0) (hy : 0 < (a 0).2) (he : p.field.eval (a 0) = 0)
    (h : Confinement.HasRay p.field (a 0) x) (k : Confinement.HasRay p.field (a 0) y)
    (hz : slice (ray p a) 0 x = 0) (hd : deriv (slice (ray p a) 0) x = 0)
    (hz' : slice (ray p a) 0 y = 0) (hd' : deriv (slice (ray p a) 0) y = 0) (hxy : x < y) :
    ratio (ray p a) x < ratio (ray p a) y := by
  have hp : admissible p := ⟨hA,⟨hq,hQ⟩,hα⟩
  have hcap := cap_of_neutral hp hreg he hy h hz hd
  rw [base_eq] at hz hd hz' hd'
  rw [(transfer ha he h).2.1,(transfer ha he k).2.1]
  exact copy.FourCycles.Variation.ray_order hp hcap ha hy he h k hz hd hz' hd' hxy

end
end ChamberSourceVariation
