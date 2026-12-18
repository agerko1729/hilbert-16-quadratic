/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Local copy of ChamberPressureIntegral.lean from the manuscript archive.
   Only imports have been renamed. -/
/- Absolute convergence of the regularized moments on finite arcs. -/
import StrandRefPressure261
import Mathlib.Analysis.Calculus.LHopital

noncomputable section
open Set Filter MeasureTheory FourCycles FourCycles.Saddle
open ChamberLoopBarrier ChamberCollision
open scoped Topology
namespace ChamberPressure
variable {p : Params} {y q A l u j c : ℝ} {f g : Branch}

def Branch.Guard (f : Branch) (p : Params) (l u : ℝ) : Prop :=
  ∃ j c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝[Ioo l u] u, c ≤ j*(p.R y/f.X y) ∧ 0 ≤ f.H y

private theorem pair {a b d : ℝ} {F : ℝ → ℝ} (h₁ : IntegrableOn F (Ioo a b))
    (h₂ : IntegrableOn F (Ioo b d)) : IntegrableOn F (Ioo a d) := by
  have hL : IntegrableOn F (Icc a b) := (integrableOn_Icc_iff_integrableOn_Ioo).mpr h₁
  have hR : IntegrableOn F (Icc b d) := (integrableOn_Icc_iff_integrableOn_Ioo).mpr h₂
  refine (hL.union hR).mono_set ?_
  intro x hx
  rcases le_total x b with hh|hh
  · exact Or.inl ⟨hx.1.le,hh⟩
  exact Or.inr ⟨hh,hx.2.le⟩

private theorem compact_piece {a b e v : ℝ} {F : ℝ → ℝ} {s : Set ℝ}
    (he : e ∉ s) (hh : Ioo a b ⊆ s) (ho : Icc a b ⊆ insert e s)
    (hc : ∀ y ∈ s, ContinuousAt F y) (hd : Tendsto F (𝓝[s] e) (𝓝 v)) :
    IntegrableOn F (Ioo a b) := by
  let J (x : ℝ) := if x = e then v else F x
  have ha : ∀ x ∈ s, J x = F x := fun x hx => ite_eq_right (ne_of_mem_of_not_mem hx he)
  have hi : ContinuousWithinAt J s e := by
    unfold ContinuousWithinAt
    rw [show J e=v from ite_eq_left rfl]
    apply hd.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (ha x hx).symm
  have hj : ContinuousOn J (Icc a b) := by
    intro y hy
    rcases ho hy with h|h
    · subst y
      exact hi.insert.mono ho
    have hen := ne_of_mem_of_not_mem h he
    have hx : J =ᶠ[𝓝 y] F := by
      filter_upwards [eventually_ne_nhds hen] with x hx
      exact ite_eq_right hx
    exact ((hc y h).congr_of_eventuallyEq hx).continuousWithinAt
  exact (hj.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
    (fun x hx => ha x (hh hx)) measurableSet_Ioo

private theorem on_left {v b : ℝ} {F : ℝ → ℝ}
    (hc : ∀ y ∈ Ioo l u, ContinuousAt F y) (hb : b < u)
    (hd : Tendsto F (𝓝[Ioo l u] l) (𝓝 v)) : IntegrableOn F (Ioo l b) := by
  apply compact_piece (by simp) (Ioo_subset_Ioo_right hb.le) ?_ hc hd
  intro x hx
  rcases hx.1.eq_or_lt with hy|hy
  · exact Or.inl hy.symm
  exact Or.inr ⟨hy,hx.2.trans_lt hb⟩

private theorem on_right {v b : ℝ} {F : ℝ → ℝ}
    (hc : ∀ y ∈ Ioo l u, ContinuousAt F y) (hb : l < b)
    (hd : Tendsto F (𝓝[Ioo l u] u) (𝓝 v)) : IntegrableOn F (Ioo b u) := by
  apply compact_piece (by simp) (Ioo_subset_Ioo_left hb.le) ?_ hc hd
  intro x hx
  rcases hx.2.eq_or_lt with hy|hy
  · exact Or.inl hy
  exact Or.inr ⟨hb.trans_le hx.1,hy⟩


def Branch.factor (f : Branch) (p : Params) (j y : ℝ) :=
  j*y^(-1-p.q)*(f.X y*f.H y)
def Branch.factorD (f : Branch) (p : Params) (j y : ℝ) :=
  y^(-1-p.q)*y*(j*(p.R y/f.X y))*f.H y

theorem Branch.Motion.accumulate (hf : f.Motion p y) (hy : 0 < y) :
    HasDerivAt (f.factor p j) (f.factorD p j y) y := by
  let hu := Real.hasDerivAt_rpow_const (p := -1-p.q) (Or.inl hy.ne')
  refine ((hu.const_mul j).fun_mul (hf.curve.fun_mul hf.adjoint)).congr_deriv ?_
  rw [Real.rpow_sub_one hy.ne']
  have hn := hf.moves
  unfold factorD speedD weightD
  field_simp; ring

theorem Branch.at_saddle (hl : 0 < l) (hu : l < u)
    (hf : f.Curve p l u) (hs : f.Saddle p l u u) (hb : f.Guard p l u) :
    ∃ b ∈ Ioo l u, IntegrableOn f.H (Ioo b u) := by
  obtain ⟨j,c,hc,hh⟩ := hb
  rw [nhdsWithin_Ioo_eq_nhdsLT hu] at hh
  obtain ⟨a,ha,hb⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hh
  obtain ⟨b,hb₀,hbu⟩ := exists_between (max_lt hu ha)
  have hlb := (le_max_left l a).trans_lt hb₀
  have hab := (le_max_right l a).trans_lt hb₀
  have hbpos := hl.trans hlb
  have h₀ : f.factor p j u = 0 := by
    simp [factor,hf.outside u (by simp)]
  have he : ContinuousWithinAt (f.factor p j) (Ioo l u) u := by
    unfold ContinuousWithinAt
    rw [h₀]
    have hw := (Real.continuousAt_rpow_const u (-1-p.q)
      (Or.inl (hl.trans hu).ne')).continuousWithinAt (s := Ioo l u)
    have hh := (hw.tendsto.const_mul j).mul hs.velocity
    rw [mul_zero] at hh
    exact hh
  have hd (y : ℝ) (hy : y ∈ Ioo l u) :=
    (hf.motion y hy).accumulate (j := j) (hl.trans hy.1)
  have hg : ContinuousOn (f.factor p j) (Icc b u) := by
    intro y hy
    rcases hy.2.eq_or_lt with he'|hy'
    · subst y
      refine he.insert.mono ?_
      intro x hx
      rcases hx.2.eq_or_lt with h|h
      · exact Or.inl h
      exact Or.inr ⟨hlb.trans_le hx.1,h⟩
    exact (hd y ⟨hlb.trans_le hy.1,hy'⟩).continuousAt.continuousWithinAt
  have hpos (y : ℝ) (hy : y ∈ Ioo b u) : 0 ≤ f.factorD p j y := by
    have hx := hbpos.trans hy.1
    obtain ⟨h₁,h₂⟩ := hb ⟨hab.trans hy.1,hy.2⟩
    have hs := hc.trans_le h₁
    unfold factorD
    positivity
  have hi := (intervalIntegral.integrableOn_deriv_of_nonneg hg
    (fun x hx => hd x ⟨hlb.trans hx.1,hx.2⟩) hpos).mono_set Ioo_subset_Ioc_self
  have hc' : ContinuousOn (fun y : ℝ => 1/(y^(-1-p.q)*y*c)) (Icc b u) := by
    intro y hy
    have hy' := hbpos.trans_le hy.1
    exact (continuousAt_const.div
      (((Real.continuousAt_rpow_const _ _ (Or.inl hy'.ne')).mul continuousAt_id).mul
        continuousAt_const) (show y^(-1-p.q)*y*c ≠ 0 by positivity)).continuousWithinAt
  have hmul := hi.mul_continuousOn_of_subset hc' measurableSet_Ioo isCompact_Icc Ioo_subset_Icc_self
  have hcont : ContinuousOn f.H (Ioo b u) := fun x hx =>
    (hf.motion x ⟨hlb.trans hx.1,hx.2⟩).adjoint.continuousAt.continuousWithinAt
  refine ⟨b,⟨hlb,hbu⟩,hmul.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  have hy' := hbpos.trans hy.1
  obtain ⟨h₁,h₂⟩ := hb ⟨hab.trans hy.1,hy.2⟩
  rw [Real.norm_eq_abs,abs_of_nonneg h₂,factorD]
  have hs : y^(-1-p.q)*y*(j*(p.R y/f.X y))*f.H y*(1/(y^(-1-p.q)*y*c)) =
      (j*(p.R y/f.X y))*f.H y/c := by
    have hwo : y^(-1-p.q) ≠ 0 := by positivity
    field_simp
  rw [hs,le_div_iff₀ hc,mul_comm (f.H y)]
  exact mul_le_mul_of_nonneg_right h₁ h₂


theorem Branch.integrable (hl : 0 < l) (ha : l < p.A) (hu : p.A < u)
    (hf : f.Curve p l u) (h₀ : ∃ h, f.Turn l u l h)
    (h₁ : (∃ h, f.Turn l u u h) ∨ (f.Saddle p l u u ∧ f.Guard p l u)) :
    IntegrableOn f.H (Ioo l u) := by
  have hc : ∀ y ∈ Ioo l u, ContinuousAt f.H y := fun y h => (hf.motion y h).adjoint.continuousAt
  obtain ⟨h,hh⟩ := h₀
  rcases h₁ with ⟨v,hv⟩|⟨hs,hb⟩
  · exact pair (on_left hc hu hh.common) (on_right hc ha hv.common)
  obtain ⟨b,hb,hi⟩ := Branch.at_saddle hl (ha.trans hu) hf hs hb
  exact pair (on_left hc hb.2 hh.common) hi

private theorem rc (hy : 0 < y) : ContinuousAt (r q) y :=
  (Real.continuousAt_rpow_const _ _ (Or.inl hy.ne')).div continuousAt_id hy.ne'

private theorem extension {w j : ℝ → ℝ} (hi : IntegrableOn w (Ioo l u))
    (hz : ∀ x ∉ Ioo l u, w x=0) (hc : ContinuousOn j (Icc l u)) :
    IntegrableOn (fun x => j x*w x) (Ioi 0) := by
  have hh := hi.continuousOn_mul_of_subset hc isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
  exact (hh.integrable_of_forall_notMem_eq_zero (by intro x hx;rw [hz x hx,mul_zero])).integrableOn

theorem smooth_moments {w : ℝ → ℝ} (hl : 0 < l)
    (hi : IntegrableOn w (Ioo l u)) (hz : ∀ x ∉ Ioo l u, w x=0) :
    IntegrableOn (mass q w) (Ioi 0) ∧ IntegrableOn (first q w) (Ioi 0) ∧
      IntegrableOn (ChamberLoopBarrier.moment q w) (Ioi 0) := by
  have hr : ContinuousOn (r q) (Icc l u) := fun _ h => (rc (hl.trans_le h.1)).continuousWithinAt
  have hd : ContinuousOn (delta q) (Icc l u) := by
    intro y hy
    have hn := hl.trans_le hy.1
    apply ContinuousAt.continuousWithinAt
    unfold delta
    fun_prop (disch := positivity)
  refine ⟨extension hi hz hr,?_,?_⟩
  · have hh : first q w=fun y => (r q y*y)*w y := by
      funext y; unfold first mass; ring
    rw [hh]
    exact extension hi hz (hr.mul continuousOn_id)
  have hh : ChamberLoopBarrier.moment q w=fun y => (r q y*delta q y)*w y := by
    funext y; unfold ChamberLoopBarrier.moment mass; ring
  rw [hh]
  exact extension hi hz (hr.mul hd)

open ChamberLoopBarrier (K pole)
theorem low (hq : 0 < q) (hh : q < 1/2) (hl : 0 < l) (ha : l < A) :
    IntegrableOn (fun y => r q y*ChamberLoopBarrier.K q A y) (Ioc 0 l) := by
  have hc : ContinuousOn (fun y => -B q A y) (Icc 0 l) := by
    intro y hy
    rcases hy.1.eq_or_lt with hh'|hh'
    · subst y; exact (bzero (hl.trans ha) hh).2.neg.continuousWithinAt
    exact (bderiv hh' (hy.2.trans_lt ha).ne).continuousAt.neg.continuousWithinAt
  apply intervalIntegral.integrableOn_deriv_of_nonneg hc
  · intro y hy
    exact (bderiv (q := q) hy.1 (hy.2.trans ha).ne).neg.congr_deriv (neg_neg _)
  exact fun y h => mul_nonneg (rpos h.1).le (kpos hq hh (hl.trans ha) h.1)

private theorem outer {w : ℝ → ℝ} (hq : 0 < q) (hh : q < 1/2)
    (hl : 0 < l) (ha : l < A) (hu : A < u)
    (hi : IntegrableOn (ChamberLoopBarrier.pole q A w) (Ioo l u))
    (he : ∀ x ∉ Ioo l u, w x=0) :
    IntegrableOn (ChamberLoopBarrier.pole q A w) (Ioi 0) := by
  have ho (x : ℝ) (hx : x ∉ Ioo l u) :
      r q x*ChamberLoopBarrier.K q A x*(-w A)=ChamberLoopBarrier.pole q A w x := by
    rw [ChamberLoopBarrier.pole,he x hx,zero_sub]
  have hl' := IntegrableOn.congr_fun ((low hq hh hl ha).mul_const (-w A))
    (fun x hx => ho x (fun h => hx.2.not_gt h.1)) measurableSet_Ioc
  have hu' := IntegrableOn.congr_fun ((tail hq (hl.trans ha) hu).1.mul_const (-w A))
    (fun x hx => ho x (fun h => (show u < x from hx).asymm h.2)) measurableSet_Ioi
  have hI : IntegrableOn (ChamberLoopBarrier.pole q A w) (Icc l u) :=
    (integrableOn_Icc_iff_integrableOn_Ioo).mpr hi
  refine ((hl'.union hI).union hu').mono_set ?_
  intro x hx
  rcases le_or_gt x l with h|h
  · exact Or.inl (Or.inl ⟨hx,h⟩)
  rcases le_or_gt x u with hu|hu
  · exact Or.inl (Or.inr ⟨h.le,hu⟩)
  exact Or.inr hu


def Branch.sec (f : Branch) (p : Params) (y : ℝ) :=
  (f.H y-f.H p.A)/(y-p.A)^2

/-- The coefficient left behind by removing the double pole. -/
theorem Branch.second_open (hp : 0 < p.A) (ha : p.A ∈ Ioo l u) (hf : ∀ y ∈ Ioo l u, f.Motion p y) :
    Tendsto (f.sec p) (𝓝[≠] p.A) (𝓝 (-(1+p.A)*f.H p.A/(2*p.A*f.X p.A))) := by
  let F (y : ℝ) := f.H y-f.H p.A
  let G (y : ℝ) := (y-p.A)^2
  let T (y : ℝ) := -(1+y)*f.H y/(2*y*f.X y)
  have hm := hf p.A ha
  have hi : ∀ᶠ y in 𝓝[≠] p.A, y ∈ Ioo l u ∧ y ≠ p.A := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ha),self_mem_nhdsWithin]
      with x hx hn
    exact ⟨hx,hn⟩
  have hF : ∀ᶠ y in 𝓝[≠] p.A, HasDerivAt F (f.weightD p y) y :=
    hi.mono (fun y hy => ((hf y hy.1).adjoint.sub_const _))
  have hG (y : ℝ) : HasDerivAt G (2*(y-p.A)) y := by
    refine (((hasDerivAt_id' y).sub_const p.A).fun_pow 2).congr_deriv ?_
    simp
  have hD : ∀ᶠ y in 𝓝[≠] p.A, 2*(y-p.A) ≠ 0 :=
    hi.mono (fun y hy => mul_ne_zero two_ne_zero (sub_ne_zero.mpr hy.2))
  have hT : ContinuousAt T p.A := by
    have hx := hm.curve.continuousAt
    have hh := hm.adjoint.continuousAt
    have hn := hm.moves
    have hA := hp
    unfold T
    fun_prop (disch := positivity)
  have hratio : Tendsto (fun y => f.weightD p y/(2*(y-p.A))) (𝓝[≠] p.A) (𝓝 (T p.A)) := by
    apply (hT.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [hi,mem_nhdsWithin_of_mem_nhds (eventually_gt_nhds hp)] with y hy hy'
    have hn := (hf _ hy.1).moves
    have he := sub_ne_zero.mpr hy.2
    unfold weightD T Params.h
    field_simp
  have hF0 : Tendsto F (𝓝[≠] p.A) (𝓝 0) := by
    have hc : ContinuousAt F p.A := (hm.adjoint.sub_const _).continuousAt
    simpa only [F,sub_self] using (hc.tendsto.mono_left nhdsWithin_le_nhds)
  have hG0 : Tendsto G (𝓝[≠] p.A) (𝓝 0) := by
    have hc : ContinuousAt G p.A := (hG _).continuousAt
    simpa only [G,sub_self,zero_pow (by decide : 2 ≠ 0)] using
      (hc.tendsto.mono_left nhdsWithin_le_nhds)
  exact HasDerivAt.lhopital_zero_nhdsNE hF (.of_forall hG) hD hF0 hG0 hratio

theorem Branch.second_of_pos (hp : 0 < p.A) (ha : p.A ∈ Ioo l u) (hf : f.Curve p l u) :
    Tendsto (f.sec p) (𝓝[≠] p.A) (𝓝 (-(1+p.A)*f.H p.A/(2*p.A*f.X p.A))) :=
  Branch.second_open hp ha hf.motion

theorem Branch.second (hp : Basic p) (ha : p.A ∈ Ioo l u) (hf : f.Curve p l u) :
    Tendsto (f.sec p) (𝓝[≠] p.A) (𝓝 (-(1+p.A)*f.H p.A/(2*p.A*f.X p.A))) :=
  Branch.second_of_pos hp.apos ha hf

private theorem regular {w : ℝ → ℝ} (hy : 0 < y) (ha : y ≠ A) (hw : ContinuousAt w y) :
    ContinuousAt (ChamberLoopBarrier.pole q A w) y := by
  have hc := rc (q := q) hy
  have hs := sub_ne_zero.mpr ha
  unfold ChamberLoopBarrier.pole ChamberLoopBarrier.K
  fun_prop (disch := positivity)

theorem Branch.removal_open (hp : 0 < p.A) (ha : p.A ∈ Ioo l u) (hf : ∀ y ∈ Ioo l u, f.Motion p y) :
    ∃ v, Tendsto (ChamberLoopBarrier.pole q p.A f.H) (𝓝[≠] p.A) (𝓝 v) := by
  let F (y : ℝ) := r q y*y*(2*q*y+(1-2*q)*p.A)
  have he : ChamberLoopBarrier.pole q p.A f.H=fun y => F y*f.sec p y := by
    funext y; unfold ChamberLoopBarrier.pole ChamberLoopBarrier.K F sec; ring
  have hc : ContinuousAt F p.A := by
    have := rc (q := q) hp
    unfold F
    fun_prop
  rw [he]
  exact ⟨_,(hc.tendsto.mono_left nhdsWithin_le_nhds).mul (Branch.second_open hp ha hf)⟩
theorem Branch.removal_of_pos (hp : 0 < p.A) (ha : p.A ∈ Ioo l u) (hf : f.Curve p l u) :
    ∃ v, Tendsto (ChamberLoopBarrier.pole q p.A f.H) (𝓝[≠] p.A) (𝓝 v) :=
  Branch.removal_open hp ha hf.motion

theorem Branch.removal (hp : Basic p) (ha : p.A ∈ Ioo l u) (hf : f.Curve p l u) :
    ∃ v, Tendsto (ChamberLoopBarrier.pole p.q p.A f.H) (𝓝[≠] p.A) (𝓝 v) :=
  Branch.removal_of_pos hp.apos ha hf



private theorem inner {w : ℝ → ℝ} {b d : ℝ} (hl : 0 < b) (hh : A ∉ Icc b d)
    (hi : IntegrableOn w (Ioo b d)) :
    IntegrableOn (ChamberLoopBarrier.pole q A w) (Ioo b d) := by
  have hr : ContinuousOn (fun y => r q y*ChamberLoopBarrier.K q A y) (Icc b d) := by
    intro y hy
    have hc := rc (q := q) (hl.trans_le hy.1)
    have hn := sub_ne_zero.mpr (ne_of_mem_of_not_mem hy hh)
    apply ContinuousAt.continuousWithinAt
    unfold ChamberLoopBarrier.K
    fun_prop (disch := positivity)
  have hm : IntegrableOn (fun y => w y-w A) (Ioo b d) :=
    hi.sub ((continuousOn_const.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
  exact hm.continuousOn_mul_of_subset hr isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self

theorem Branch.pole_range (hp : 0 < p.A) (h0 : 0 < q) (hq : q < 1/2)
    (hl : 0 < l) (ha : l < p.A) (hu : p.A < u)
    (hf : f.Curve p l u) (hi : IntegrableOn f.H (Ioo l u)) :
    IntegrableOn (ChamberLoopBarrier.pole q p.A f.H) (Ioi 0) := by
  obtain ⟨a,ha₀,ha₁⟩ := exists_between ha
  obtain ⟨b,hb₀,hb₁⟩ := exists_between hu
  apply outer h0 hq hl ha hu _ hf.outside
  have hl' := inner (q := q) (A := p.A) hl (fun h => ha₁.not_ge h.2)
    (hi.mono_set (Ioo_subset_Ioo_right (ha₁.trans hu).le))
  have hu' := inner (q := q) (A := p.A) (hp.trans hb₀) (fun h => hb₀.not_ge h.1)
    (hi.mono_set (Ioo_subset_Ioo_left (ha.trans hb₀).le))
  obtain ⟨v,hv⟩ := Branch.removal_of_pos (q := q) hp ⟨ha,hu⟩ hf
  have hmid (y : ℝ) (hy : y ∈ Ioo l u) (hn : y ≠ p.A) :=
    regular (q := q) (hl.trans hy.1) hn (hf.motion y hy).adjoint.continuousAt
  apply pair hl' (pair (pair (b := p.A) ?_ ?_) hu')
  · exact on_right (l := l) (fun y h => hmid y ⟨h.1,h.2.trans hu⟩ h.2.ne) ha₀
      (hv.mono_left (nhdsWithin_mono _ (fun _ h => h.2.ne)))
  exact on_left (u := u) (fun y h => hmid y ⟨ha.trans h.1,h.2⟩ h.1.ne') hb₁
    (hv.mono_left (nhdsWithin_mono _ (fun _ h => h.1.ne')))

theorem Branch.pole_integrable (hp : Basic p) (hq : p.q < 1/2)
    (hl : 0 < l) (ha : l < p.A) (hu : p.A < u)
    (hf : f.Curve p l u) (hi : IntegrableOn f.H (Ioo l u)) :
    IntegrableOn (ChamberLoopBarrier.pole p.q p.A f.H) (Ioi 0) :=
  Branch.pole_range hp.apos hp.qpos hq hl ha hu hf hi


open ChamberAscent
/-- All four moments exist, with their first-pressure identity.
    A regular turn needs matching finite adjoint limits. At a
    saddle the guard estimates control the divergent branch. -/
theorem integrals (hp : Basic p) (hq : p.q < 1/2)
    (hl : 0 < l) (ha : l < p.A) (hu : p.A < u)
    (hf : f.Curve p l u) (hg : g.Curve p l u)
    (h₀ : ∃ h, f.Turn l u l h ∧ g.Turn l u l h)
    (h₁ : (∃ h, f.Turn l u u h ∧ g.Turn l u u h) ∨
      (f.Saddle p l u u ∧ g.Saddle p l u u ∧ f.Guard p l u ∧ g.Guard p l u)) :
    ∃ M m d S, Row p.q p.A (E f g) M m d S ∧
      Identity p.q p.A p.α p.β p.θ M m d S := by
  have he : End p f g l u u := by
    rcases h₁ with h|h
    · exact Or.inl h
    exact Or.inr ⟨h.1,h.2.1⟩
  have hj := joined_finite hp hq hl ha hu hf hg (Or.inl h₀) he
  obtain ⟨h,hf₀,hg₀⟩ := h₀
  have hif : IntegrableOn f.H (Ioo l u) := by
    apply Branch.integrable hl ha hu hf ⟨h,hf₀⟩
    rcases h₁ with ⟨v,hv,_⟩|hs
    · exact Or.inl ⟨v,hv⟩
    exact Or.inr ⟨hs.1,hs.2.2.1⟩
  have hig : IntegrableOn g.H (Ioo l u) := by
    apply Branch.integrable hl ha hu hg ⟨h,hg₀⟩
    rcases h₁ with ⟨v,_,hv⟩|hs
    · exact Or.inl ⟨v,hv⟩
    exact Or.inr ⟨hs.2.1,hs.2.2.2⟩
  let w := E f g
  have hi : IntegrableOn w (Ioo l u) := hif.sub hig
  obtain ⟨hM,hm,hd⟩ := smooth_moments (q := p.q) hl hi
    (by intro x hx;unfold w E;rw [hf.outside x hx,hg.outside x hx,sub_self])
  have hP : IntegrableOn (ChamberLoopBarrier.pole p.q p.A w) (Ioi 0) := by
    have hE : ChamberLoopBarrier.pole p.q p.A w =
        fun y => ChamberLoopBarrier.pole p.q p.A f.H y - ChamberLoopBarrier.pole p.q p.A g.H y := by
      funext y; unfold ChamberLoopBarrier.pole w E; ring
    rw [hE]
    exact (Branch.pole_integrable hp hq hl ha hu hf hif).sub
      (Branch.pole_integrable hp hq hl ha hu hg hig)
  have hrow : Row p.q p.A w (∫ y in Ioi 0, mass p.q w y)
      (∫ y in Ioi 0, first p.q w y) (∫ y in Ioi 0, ChamberLoopBarrier.moment p.q w y)
      (-(∫ y in Ioi 0, ChamberLoopBarrier.pole p.q p.A w y)) :=
    ⟨⟨hM,rfl⟩,⟨hm,rfl⟩,⟨hd,rfl⟩,⟨hP,(neg_neg _).symm⟩⟩
  exact ⟨_,_,_,_,hrow,first_moment hp hj hrow⟩

end ChamberPressure
