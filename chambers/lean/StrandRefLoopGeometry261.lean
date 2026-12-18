/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Local copy of ChamberLoopGeometry.lean from the manuscript archive.
   Only imports have been renamed. -/
import StrandRefRightClock261
import StrandRefHigh261
import AscendNegativeVariation261
import StrandRefCoercive261
import StrandRefAscent261

/-!
From one physical neutral return and an enclosing homoclinic
trajectory to the switch conditions of ChamberLoopBarrier.
No lower bound on the number of other cycles is used. The last
theorem uses the stated moment, normalization and pressure assumptions.

The time truncation and the maximum ordinate argument adapt
FourCycles.SlideCut, FourCycles.Traversal and FourCycles.StableBox
from agerko1729/hilbert-16-quadratic, commit
6d37592575d94f88fe62dfdfc4c5bff25506a7fd.
-/

open Set Filter FourCycles ChamberRight
open scoped Topology ContDiff
noncomputable section
namespace ChamberLoopGeometry

section

open Slide Response
namespace Terminal
variable {c : Perko.Chart} {s : Side c} {k h : ℝ} (v : sideShot s k h)

def row (t : ℝ) := s.x (v.z t)
def time := Function.invFunOn (row v) (Icc 0 v.d)

theorem zero : row v 0=h := by rw [row,v.start]; exact s.xy rfl
theorem endrow : row v v.d=0 := by simp [row,Side.x,v.endrow]
theorem dr {t : ℝ} (ht : t ∈ Icc 0 v.d) : HasDerivAt (row v)
    (s.e*((oriented c.field k).eval (v.z t)).2) t := by
  have hd : HasDerivAt (fun t => (v.z t).2) ((oriented c.field k).eval (v.z t)).2 t := (v.ode t ht).snd
  exact (hd.sub_const s.m).const_mul s.e

theorem rc : ContinuousOn (row v) (Icc 0 v.d) := fun _ ht => (dr v ht).continuousAt.continuousWithinAt

theorem fall (hp : 0 < h) : StrictAntiOn (row v) (Icc 0 v.d) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (rc v)
  rw [interior_Icc]
  intro t ht
  rw [(dr v (Ioo_subset_Icc_self ht)).deriv]
  have hh := v.forward t (Ioo_subset_Ioc_self ht)
  change 0 < (s.m-(s.m+s.e*h))*((oriented c.field k).eval (v.z t)).2 at hh
  exact neg_of_mul_neg_left (by linarith only [hh]) hp.le

theorem onto : SurjOn (row v) (Icc 0 v.d) (Icc 0 h) := by
  simpa only [zero,endrow] using! intermediate_value_Icc' v.pos.le (rc v)

theorem inside {x : ℝ} (hx : x ∈ Icc 0 h) : time v x ∈ Icc 0 v.d :=
  (onto v).mapsTo_invFunOn hx
theorem reading {x : ℝ} (hx : x ∈ Icc 0 h) : row v (time v x) = x :=
  (onto v).rightInvOn_invFunOn hx

theorem tc (hp : 0 < h) : ContinuousOn (time v) (Icc 0 h) := by
  rw [continuousOn_iff_isClosed]
  intro u hu
  refine ⟨row v '' (Icc 0 v.d ∩ u),
    ((isCompact_Icc.inter_right hu).image_of_continuousOn ((rc v).mono inter_subset_left)).isClosed,?_⟩
  ext x
  constructor
  · exact fun hx => ⟨⟨time v x,⟨inside v hx.2,hx.1⟩,reading v hx.2⟩,hx.2⟩
  rintro ⟨⟨t,ht,rfl⟩,hx⟩
  have he := (fall v hp).injOn.leftInvOn_invFunOn ht.1
  exact ⟨show time v (row v t) ∈ u by unfold time; rw [he]; exact ht.2,hx⟩

theorem stop (hp : 0 < h) : time v h=0 := by
  exact (fall v hp).injOn (inside v (right_mem_Icc.mpr hp.le)) (left_mem_Icc.mpr v.pos.le)
    ((reading v (right_mem_Icc.mpr hp.le)).trans (zero v).symm)

def sample (x : ℝ) := ∫ t in 0..time v x, (oriented c.field k).trace (v.z t)

theorem sample_cont (hp : 0 < h) : ContinuousOn (sample v) (Icc 0 h) := by
  let F := oriented c.field k
  have hc : Continuous F.trace := by unfold Field.trace Poly.dx Poly.dy; fun_prop
  have hq : ContinuousOn (fun t => F.trace (v.z t)) (Icc 0 v.d) :=
    fun _ ht => (hc.continuousAt.comp (v.ode _ ht).continuousAt).continuousWithinAt
  have hu : ContinuousOn (fun t => ∫ u in 0..t, F.trace (v.z u)) (Icc 0 v.d) := by
    rw [←uIcc_of_le v.pos.le] at hq ⊢
    exact intervalIntegral.continuousOn_primitive_interval (hq.integrableOn_compact isCompact_uIcc)
  exact hu.comp (tc v hp) (fun _ hx => inside v hx)

theorem sample_zero (hp : 0 < h) : sample v h=0 := by simp [sample,stop v hp]

/-- The divergence at a moving section is the trace along the
original physical shot up to that section. -/
theorem divergence {x : ℝ} (hx : x ∈ Ico 0 h) : Slide.integral (move s x) k (h-x)=sample v x := by
  have hm := Ico_subset_Icc_self hx
  have hp := hx.1.trans_lt hx.2
  have hi := inside v hm
  have ht : 0 < time v x := hi.1.lt_of_ne (by
    intro hn
    have he := reading v hm
    rw [←hn,zero] at he
    exact he.symm.not_lt hx.2)
  have hy : (v.z (time v x)).2 = s.y x :=
    (s.yx _).symm.trans (congrArg s.y (reading v hm))
  let q : Shot (oriented c.field k) (turning s h) (s.y x) := {
    z := v.z, d := time v x,pos := ht,ode := fun t hu => v.ode _ ⟨hu.1,hu.2.trans hi.2⟩,
    start := v.start, endrow := hy,
    forward := by
      intro t hu
      have he : s.y x-s.y h=(h-x)/h*(s.m-s.y h) := by unfold Side.y; field_simp; ring
      change 0 < (s.y x-s.y h)*_
      rw [he,mul_assoc]
      exact mul_pos (div_pos (sub_pos.mpr hx.2) hp) (v.forward _ ⟨hu.1,hu.2.trans hi.2⟩) }
  rw [Slide.integral,move_turn]
  exact q.divergence

end Terminal

def clip (f : ℝ → ℝ) (h x : ℝ) := if x < h then f x else 0
theorem clip_pos {f : ℝ → ℝ} {h x : ℝ} (hx : x < h) : clip f h x=f x := ite_eq_left hx
theorem clip_end {f : ℝ → ℝ} {h x : ℝ} (hx : h ≤ x) : clip f h x=0 := ite_eq_right hx.not_gt

theorem inner_cont {c : Perko.Chart} {s : Side c} {h : ℝ} (v : Active s h) :
    ContinuousOn (clip (Interior.G s h) h) (Icc 0 h) := by
  let f := v.shots.some
  let E := fun x => Real.exp (Terminal.sample f.ret x - Terminal.sample f.launch x)
  let J := fun x => - Terminal.sample f.ret x + (1+2*c.q)*Real.log (s.y x)
  have he : ContinuousOn E (Icc 0 h) :=
    ((Terminal.sample_cont f.ret v.pos).sub (Terminal.sample_cont f.launch v.pos)).rexp
  have hr : ContinuousOn s.y (Icc 0 h) := fun t _ => (row_deriv s t).continuousAt.continuousWithinAt
  have hj : ContinuousOn J (Icc 0 h) :=
    (Terminal.sample_cont f.ret v.pos).neg.add (continuousOn_const.mul (hr.log (fun x hx => (v.toReturning.rows x hx).ne')))
  let G := fun x => Real.exp (J x-Interior.J s h 0)*(1-E x)/(1-Interior.e s h 0)
  have hc : ContinuousOn G (Icc 0 h) :=
    (((hj.sub continuousOn_const).rexp.mul (continuousOn_const.sub he)).div_const _)
  apply hc.congr
  intro x hx
  rcases hx.2.lt_or_eq with hl|heq
  · have hm : x ∈ Ico 0 h := ⟨hx.1,hl⟩
    let w := v.cut hm
    have ht := w.shots.some.divergence w.toReturning
    rw [show (move s x).e=s.e from rfl,Terminal.divergence f.launch hm,Terminal.divergence f.ret hm] at ht
    rw [clip_pos hl,Interior.G]
    have h₁ : Interior.J s h x=J x := by rw [Interior.J,Terminal.divergence f.ret hm]
    have h₂ : Interior.e s h x=E x := by unfold Interior.e ChamberLeft.Pressure.e; rw [ht,neg_sub]
    rw [h₁,h₂]
  subst x
  rw [clip_end le_rfl]
  simp only [G,E,Terminal.sample_zero f.ret v.pos,Terminal.sample_zero f.launch v.pos,sub_self,
    Real.exp_zero,mul_zero,zero_div]

theorem regular_cont {p : Params} {M τ : ℝ → ℝ} {E h : ℝ}
    (d : (Saddle.Measure.upper p).Data M τ E h) (hp : p.saddleRange) :
    ContinuousOn (clip (Regular.pair d hp).G h) (Icc 0 h) := by
  let f := fun t => Regular.C τ E / d.v.R t - Regular.C τ E / d.v.U t
  have hc : ContinuousOn f (Icc 0 h) := by
    rw [←d.height]
    exact (continuousOn_const.div d.v.continuous_R (fun _ hx => (d.v.labels hx).2.ne')).sub
      (continuousOn_const.div d.v.continuous_U (fun _ hx => (d.v.labels hx).1.ne'))
  apply hc.congr
  intro x hx
  rcases hx.2.lt_or_eq with hl|he
  · rw [clip_pos hl]
    have hm : x ∈ Ico 0 d.v.h := by rw [d.height]; exact ⟨hx.1,hl⟩
    change Regular.C τ E / D d.v.g (E,x) - Regular.C τ E / D d.v.f (E,x) = _
    rw [(d.v.right hm).2,(d.v.left hm).2]
  subst x
  rw [clip_end le_rfl]
  have he : d.v.R h=d.v.U h := by
    have hh : d.v.R d.v.h=d.v.U d.v.h := by rw [Traversal.R,Traversal.U,d.v.turn]
    rwa [d.height] at hh
  simp [f,he]

end

section

open Saddle
variable {p : Params} {Γ : Orbit} {P : ℝ → ℝ} {r : ℝ}

theorem bottom (c : Homoclinic p) : 0 < p.R (p.A-c.M) := by
  have ha := sub_pos.mpr c.positive
  have he : p.field.eval (c.z 0)=(p.R (p.A-c.M),0) := by rw [c.turn,p.field_nullcline ha.ne']
  have hp (t : ℝ) (ht : 0 < t) : 0 < (p.field.eval (c.z t)).2 := by
    simpa only [one_mul] using c.advance 1 t (by norm_num) ht
  rcases lt_trichotomy (p.R (p.A-c.M)) 0 with hh|hh|hh
  · let f := fun t => (p.field.eval (c.z t)).2
    have hf : f 0=0 := congrArg Prod.snd he
    have hg : f = fun t => (c.z t).1*(c.z t).2+p.A/(1+2*p.q) := by
      funext t; unfold f; rw [p.field_eval]
    have h₁ : HasDerivAt (fun t => (c.z t).1) (p.R (p.A-c.M)) 0 := by
      have hd := c.ode 0
      rw [he] at hd
      exact hd.fst
    have h₂ : HasDerivAt (fun t => (c.z t).2) 0 0 := by
      have hd := c.ode 0
      rw [he] at hd
      exact hd.snd
    have hk : deriv f 0 < 0 := by
      have hd : HasDerivAt f (p.R (p.A-c.M)*(p.A-c.M)) 0 := by
        rw [hg]
        refine ((h₁.mul h₂).add_const _).congr_deriv ?_
        rw [c.turn,mul_zero,add_zero]
      rw [hd.deriv]
      exact mul_neg_of_neg_of_pos hh ha
    have ht := eventually_nhdsWithin_sign_eq_of_deriv_neg hk hf
    obtain ⟨t,ht,hu⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1))
      (ht.filter_mono nhdsWithin_le_nhds)).exists
    rw [sign_neg (sub_neg.mpr ht.1),sign_eq_neg_one_iff] at hu
    exact (hu.not_gt (hp t ht.1)).elim
  · have hz : p.field.eval (c.z 0)=0 := by rw [he,hh]; rfl
    have hm : p.field.Solution (fun _ => c.z 0) := by
      intro t; rw [hz]; exact hasDerivAt_const _ _
    have hv : c.z = fun _ => c.z 0 := (show p.field.Solution c.z from c.ode).unique hm (a := 0) rfl
    have hu := congrFun hv 1
    have hn := hp 1 zero_lt_one
    rw [hu,hz] at hn
    exact (lt_irrefl _ hn).elim
  exact hh

namespace Negative
variable (u : ChamberNegativeVariation.admissible p)
theorem coefficients (hA : 0 < p.A) (hlo : -1/2 < p.q) (hhi : p.q < 0) (hθ : 0 ≤ p.θ)
    (hα : 0 < p.α) (hΓ : Γ ⊆ upperHalfPlane) (hr : ReturnAt p.field Γ P r) (hn : deriv P r=1) :
    ChamberNegativeVariation.admissible p := by
  have hk : 0 < p.k := by unfold Params.k; linarith
  have hp : p.saddleRange := ⟨hA,hk.ne',hhi.ne,by linarith⟩
  have h : NegativeSink p := ⟨hp,by linarith,hhi,hα,hθ⟩
  obtain ⟨L,_,d,hd⟩ := flights_of_return hp hΓ hr
  rw [hn,←Real.exp_zero] at hd
  have ht := sub_eq_zero.mp (Real.exp_injective hd.symm)
  obtain ⟨hθ,hβ,hs,hf⟩ := h.bounds ht.le
  have hg : p.γ ≤ 0 := by
    unfold Params.γ
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hhi.le (by linarith)) (sq_nonneg _)
  have hc : 0 < p.C := by rw [theta_eq] at hθ; linarith only [hθ,div_nonpos_of_nonpos_of_nonneg hg hk.le]
  exact ⟨hA,⟨⟨by linarith,hhi⟩,by linarith,hc.ne',hθ⟩,hα,hβ,hs,hf⟩

def T (p : Params) (x y z : ℝ) := p.C*x*y*z+(p.A-1)*p.A*p.t+p.q*p.A^2*p.t^2*(1/x+1/y+1/z)

theorem chord {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (y-x)*p.R z+(z-y)*p.R x-(z-x)*p.R y=(y-x)*(z-y)*(z-x)/(x*y*z)*T p x y z := by
  rw [p.R_expand hx.ne',p.R_expand hy.ne',p.R_expand hz.ne']
  unfold T
  field_simp
  ring

include u

theorem sink : ChamberLeft.Sink p := by
  obtain ⟨ha,⟨⟨hl,hq⟩,_,_,hθ⟩,hα,hβ,_⟩ := u
  exact ⟨ha,by linarith,by linarith,hq.ne,hθ.le,hα,hβ.le⟩
theorem gamma : p.γ ≤ 0 := by
  unfold Params.γ
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg u.2.1.1.2.le
    (by linarith only [(sink u).lo])) (sq_nonneg _)
theorem C : 0 < p.C := by
  have hθ := u.2.1.2.2.2
  rw [theta_eq] at hθ
  linarith only [hθ,div_nonpos_of_nonpos_of_nonneg (gamma u) (sink u).kpos.le]

theorem slope_bound {y : ℝ} (hy : p.A < y) : slope p y < 0 :=
  (ChamberNegativeVariation.copy.FourCycles.Variation.Exterior.slope_bound u hy).trans_le (gamma u)

theorem high (c : Homoclinic p) {y : ℝ} (hy : y ∈ Ioo p.A (p.A+c.h)) : p.R y < 0 := by
  have hd (x : ℝ) (hx : x ∈ Ioi p.A) := W_deriv_all p (sink u).range (sink u).ne (u.1.trans hx) hx.ne'
  have hf : StrictAntiOn (Saddle.W p) (Ioi p.A) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi _) (fun t ht => (hd _ ht).continuousAt.continuousWithinAt)
    rw [interior_Ioi]
    intro x hx
    rw [(hd _ hx).deriv]
    exact mul_neg_of_neg_of_pos (slope_bound u hx) (heightD_right p (u.1.trans hx) hx)
  have hg := hf hy.1 (hy.1.trans hy.2) hy.2
  unfold Saddle.W at hg
  rw [c.saddle,mul_zero,zero_div] at hg
  have hv := (div_pos_iff_of_pos_right (mul_pos (sub_pos.mpr hy.1)
    (add_pos zero_lt_one (u.1.trans hy.1)))).mp hg
  exact neg_of_mul_pos_right hv (neg_nonpos.mpr (S_pos p (u.1.trans hy.1)).le)

/-- Scaled second divided differences of the horizontal nullcline
polynomial increase from one ordered triple to the next. -/
theorem low (c : Homoclinic p) {m x : ℝ} (hm : 0 < m) (hr : 0 < p.R (p.A-m))
    (hx : x ∈ Icc m c.M) : 0 < p.R (p.A-x) := by
  rcases hx.1.eq_or_lt with rfl|hl
  · exact hr
  rcases hx.2.lt_or_eq with hu|he
  swap
  · rw [he]; exact bottom c
  let a := p.A-c.M
  let b := p.A-x
  let d := p.A-m
  have ha : 0 < a := sub_pos.mpr c.positive
  have hab : a < b := sub_lt_sub_left hu _
  have hbd : b < d := sub_lt_sub_left hl _
  have hdA : d < p.A := sub_lt_self _ hm
  have hb := ha.trans hab
  have hd := hb.trans hbd
  have hA := u.1
  have haA := (hab.trans hbd).trans hdA
  have hs : T p a b d < T p b d p.A := by
    have hc := C u
    have hk := mul_lt_mul_of_pos_left haA (show 0 < p.C*b*d by positivity)
    have hq : p.q*p.A^2*p.t^2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg u.2.1.1.2.le (sq_nonneg _)) (sq_nonneg _)
    have hv := mul_le_mul_of_nonpos_left (one_div_lt_one_div_of_lt ha haA).le hq
    unfold T
    linarith only [hk,hv]
  by_contra! hn
  change p.R b ≤ 0 at hn
  change 0 < p.R d at hr
  have ht : 0 < p.R a := bottom c
  have hw := (sink u).rneg
  have h₁ : 0 < T p a b d := by
    apply pos_of_mul_pos_right _ (show 0 ≤ (b-a)*(d-b)*(d-a)/(a*b*d) by
      have hh := hab.trans hbd; positivity)
    rw [←chord ha hb hd]
    linarith only [mul_pos (sub_pos.mpr hab) hr,mul_pos (sub_pos.mpr hbd) ht,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hab.trans hbd).le) hn]
  have h₂ : T p b d p.A < 0 := by
    apply neg_of_mul_neg_right _ (show 0 ≤ (d-b)*(p.A-d)*(p.A-b)/(b*d*p.A) by
      have hh := hbd.trans hdA; positivity)
    rw [←chord hb hd hA]
    linarith only [mul_neg_of_pos_of_neg (sub_pos.mpr hbd) hw,mul_pos (sub_pos.mpr (hbd.trans hdA)) hr,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hdA.le) hn]
  exact h₂.not_gt (h₁.trans hs)

end Negative

end

section

variable {m M A l L n σ τ x y : ℝ}

/-- The inner weight vanishes at its first endpoint. The outer
weight is positive up to a further point, possibly a terminal switch. -/
structure Wing (m M : ℝ) where
  i : ℝ → ℝ
  o : ℝ → ℝ
  mpos : 0 < m
  farther : m < M
  initial : i 0=1 ∧ o 0=1
  ic : ContinuousOn i (Icc 0 m)
  oc : ContinuousOn o (Icc 0 m)
  ip : ∀ x ∈ Ico 0 m, 0 < i x
  iz : ∀ x, m ≤ x → i x=0
  fall : AntitoneOn i (Ico 0 m)
  op : ∀ x ∈ Ico 0 M, 0 < o x
  rise : StrictMonoOn (fun x => o x/i x) (Ico 0 m)

namespace Wing
variable (w : Wing m M)
def signed (σ τ x : ℝ) := σ*w.o x-τ*w.i x
def g (σ τ x : ℝ) := σ*(w.o x/w.i x)-τ

theorem start : w.signed σ τ 0=σ-τ := by rw [signed,w.initial.1,w.initial.2,mul_one,mul_one]
theorem end_pos (hσ : 0 < σ) (hx : x ∈ Ico m M) : 0 < w.signed σ τ x := by
  rw [signed,w.iz _ hx.1,mul_zero,sub_zero]
  exact mul_pos hσ (w.op _ ⟨w.mpos.le.trans hx.1,hx.2⟩)
theorem cont : ContinuousOn (w.signed σ τ) (Icc 0 m) :=
  (continuousOn_const.mul w.oc).sub (continuousOn_const.mul w.ic)

theorem repr (hx : x ∈ Ico 0 m) : w.signed σ τ x=w.i x*w.g σ τ x := by
  have hi := (w.ip _ hx).ne'
  unfold signed g
  field_simp

theorem g_rise (hσ : 0 < σ) : StrictMonoOn (w.g σ τ) (Ico 0 m) := by
  intro x hx y hy hxy
  exact sub_lt_sub_right (mul_lt_mul_of_pos_left (w.rise hx hy hxy) hσ) _

/-- When the section value is nonnegative, every open-row value
before the last switch is strictly positive. -/
theorem positive (hσ : 0 < σ) (ht : τ ≤ σ) (hx : x ∈ Ioo 0 M) : 0 < w.signed σ τ x := by
  rcases lt_or_ge x m with hl|hl
  swap
  · exact w.end_pos hσ ⟨hl,hx.2⟩
  have hm : x ∈ Ico 0 m := ⟨hx.1.le,hl⟩
  rw [w.repr hm]
  apply mul_pos (w.ip _ hm)
  have hr := w.g_rise (τ := τ) hσ (left_mem_Ico.mpr w.mpos) hm hx.1
  have hz : w.g σ τ 0=σ-τ := by simp [g,w.initial.1,w.initial.2]
  rw [hz] at hr
  exact (sub_nonneg.mpr ht).trans_lt hr

theorem crossing (hσ : 0 < σ) (ht : σ < τ) :
    ∃ b ∈ Ioo 0 m, w.signed σ τ b=0 ∧ StrictMonoOn (w.signed σ τ) (Icc 0 b) ∧
      ∀ x ∈ Ioo b M, 0 < w.signed σ τ x := by
  have hn : w.signed σ τ 0 < 0 := by rw [w.start]; exact sub_neg.mpr ht
  obtain ⟨b,hb,he⟩ := intermediate_value_Ioo w.mpos.le w.cont ⟨hn,w.end_pos hσ ⟨le_rfl,w.farther⟩⟩
  have hu := Ioo_subset_Ico_self hb
  have hg : w.g σ τ b=0 := by
    rw [w.repr hu] at he
    exact (mul_eq_zero.mp he).resolve_left (w.ip _ hu).ne'
  have hs := w.g_rise (τ := τ) hσ
  refine ⟨b,hb,he,?_,?_⟩
  · intro x hx y hy hxy
    have hi : x ∈ Ico 0 m := ⟨hx.1,hx.2.trans_lt hb.2⟩
    have ho : y ∈ Ico 0 m := ⟨hy.1,hy.2.trans_lt hb.2⟩
    have hh := (hs.monotoneOn ho hu hy.2).trans_eq hg
    rw [w.repr hi,w.repr ho]
    exact (mul_lt_mul_of_pos_left (hs hi ho hxy) (w.ip _ hi)).trans_le
      (mul_le_mul_of_nonpos_right (w.fall hi ho hxy.le) hh)
  intro x hx
  rcases lt_or_ge x m with hl|hl
  swap
  · exact w.end_pos hσ ⟨hl,hx.2⟩
  have hi : x ∈ Ico 0 m := ⟨(hb.1.trans hx.1).le,hl⟩
  rw [w.repr hi]
  exact mul_pos (w.ip _ hi) (hg.symm.trans_lt (hs hu hi hx.1))

end Wing

def join (A : ℝ) (left right : ℝ → ℝ) (y : ℝ) := if y ≤ A then left (A-y) else right (y-A)

/-- The two alternatives in the centered integral tests. -/
def OneSwitch (n : ℝ) (w : ℝ → ℝ) :=
  (∀ y ∈ Ioc 0 n, 0 ≤ w y) ∧ (∀ y ∈ Ioi n, w y ≤ 0) ∧
  ∃ a b, 0 ≤ a ∧ a < b ∧ b ≤ n ∧ ∀ y ∈ Ioo a b, 0 < w y

def ThreeSwitches (A n : ℝ) (w : ℝ → ℝ) :=
  ∃ l L, ChamberLoopBarrier.Switches A l L w ∧ L < n ∧
    (∀ y ∈ Ioc L n, 0 ≤ w y) ∧ (∀ y ∈ Ioi n, w y ≤ 0)

namespace Wing
variable (u : Wing m M) (v : Wing l n)
def difference (A σ τ : ℝ) := join A (u.signed σ τ) (v.signed σ τ)

theorem left (hy : y ≤ A) : u.difference v A σ τ y=u.signed σ τ (A-y) := ite_eq_left hy
theorem section_eq : u.difference v A σ τ A=σ-τ := by rw [u.left v le_rfl,sub_self,u.start]
theorem right (hy : A ≤ y) : u.difference v A σ τ y=v.signed σ τ (y-A) := by
  rcases hy.eq_or_lt with rfl|hl
  · rw [u.section_eq,sub_self,v.start]
  exact ite_eq_right hl.not_ge

theorem pattern (hm : M < A) (ho : ∀ x, M ≤ x → u.o x=0)
    (hz : v.o n=0) (hv : ∀ x, n < x → v.o x ≤ 0) (hσ : 0 < σ) :
    (τ ≤ σ → OneSwitch (A+n) (u.difference v A σ τ)) ∧
    (σ < τ → ThreeSwitches A (A+n) (u.difference v A σ τ)) := by
  let f := u.difference v A σ τ
  have ha := (u.mpos.trans u.farther).trans hm
  have hn := v.mpos.trans v.farther
  have h₀ : f A=σ-τ := u.section_eq v
  have h₁ (y : ℝ) (hy : M ≤ A-y) : u.signed σ τ (A-y)=0 := by
    rw [signed,ho _ hy,u.iz _ (u.farther.le.trans hy)]
    ring
  have h₂ : v.signed σ τ n=0 := by rw [signed,hz,v.iz _ v.farther.le]; ring
  have h₃ (y : ℝ) (hy : A+n < y) : f y ≤ 0 := by
    change u.difference v A σ τ y ≤ _
    have ht : n < y-A := by linarith
    rw [u.right v (by linarith),signed,v.iz _ (v.farther.trans ht).le,mul_zero,sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hσ.le (hv _ ht)
  have hlow : ∀ y ∈ Ioo (A-M) (A-m), 0 < f y := by
    intro y hy
    change 0 < u.difference v A σ τ y
    rw [u.left v (by linarith [u.mpos,hy.2])]
    exact u.end_pos hσ ⟨by linarith [hy.2],by linarith [hy.1]⟩
  constructor
  · intro ht
    refine ⟨?_,h₃,A-M,A-m,(sub_pos.mpr hm).le,sub_lt_sub_left u.farther _,by linarith [u.mpos],hlow⟩
    intro y hy
    rcases lt_trichotomy y A with hl|rfl|hr
    · rw [u.left v hl.le]
      rcases le_or_gt M (A-y) with hh|hh
      · exact (h₁ y hh).ge
      exact (u.positive hσ ht ⟨sub_pos.mpr hl,hh⟩).le
    · rw [u.section_eq]; exact sub_nonneg.mpr ht
    rw [u.right v hr.le]
    rcases (show y-A ≤ n by linarith [hy.2]).lt_or_eq with hh|hh
    · exact (v.positive hσ ht ⟨sub_pos.mpr hr,hh⟩).le
    rw [hh,h₂]
  intro ht
  obtain ⟨x,hx,hxl,hxi,hxp⟩ := u.crossing hσ ht
  obtain ⟨z,hz',hzl,hzi,hzp⟩ := v.crossing hσ ht
  have hx' := hx.2.trans u.farther
  have hz'' := hz'.2.trans v.farther
  have hlo : A-x < A := sub_lt_self _ hx.1
  have hhi : A < A+z := lt_add_of_pos_right _ hz'.1
  have hneg : f A < 0 := by rw [h₀]; exact sub_neg.mpr ht
  have hl : AntitoneOn f (Icc (A-x) A) := by
    intro b hb d hd hbd
    unfold f
    rw [u.left v hb.2,u.left v hd.2]
    exact hxi.monotoneOn ⟨sub_nonneg.mpr hd.2,by linarith [hd.1]⟩
      ⟨sub_nonneg.mpr hb.2,by linarith [hb.1]⟩ (sub_le_sub_left hbd _)
  have hr : MonotoneOn f (Icc A (A+z)) := by
    intro b hb d hd hbd
    unfold f
    rw [u.right v hb.1,u.right v hd.1]
    exact hzi.monotoneOn ⟨sub_nonneg.mpr hb.1,by linarith [hb.2]⟩
      ⟨sub_nonneg.mpr hd.1,by linarith [hd.2]⟩ (sub_le_sub_right hbd _)
  have hxl' : f (A-x)=0 := by unfold f; rw [u.left v hlo.le,sub_sub_cancel,hxl]
  have hzl' : f (A+z)=0 := by unfold f; rw [u.right v hhi.le,add_sub_cancel_left,hzl]
  refine ⟨A-x,A+z,⟨sub_pos.mpr (hx'.trans hm),hlo,hhi,hneg,?_,?_,hl⟩,by linarith,?_,h₃⟩
  · intro y hy
    rcases hy.2.lt_or_eq with hy|rfl
    swap
    · exact hxl'.ge
    rw [u.left v (hy.trans hlo).le]
    rcases le_or_gt M (A-y) with hh|hh
    · exact (h₁ y hh).ge
    exact (hxp _ ⟨by linarith,hh⟩).le
  · intro y hy
    rcases le_total y A with hh|hh
    · exact ⟨hl ⟨hy.1,hh⟩ (right_mem_Icc.mpr hlo.le) hh,
        (hl (left_mem_Icc.mpr hlo.le) ⟨hy.1,hh⟩ hy.1).trans_eq hxl'⟩
    exact ⟨hr (left_mem_Icc.mpr hhi.le) ⟨hh,hy.2⟩ hh,
      (hr ⟨hh,hy.2⟩ (right_mem_Icc.mpr hhi.le) hy.2).trans_eq hzl'⟩
  intro y hy
  rw [u.right v (hhi.trans hy.1).le]
  rcases (show y-A ≤ n by linarith [hy.2]).lt_or_eq with hh|hh
  · exact (hzp _ ⟨by linarith [hy.1],hh⟩).le
  rw [hh,h₂]

end Wing

end

section

open Response Saddle Slide
variable {p : Params} {Γ : Orbit} {P : ℝ → ℝ} {r : ℝ} {c : Homoclinic p}

structure Data (Γ : Orbit) (c : Homoclinic p) where
  hp : p.saddleRange
  L : Loop p.field
  d : TwoArcs p L
  same : Set.range L.z = Γ
  upper : Active (Measure.upper p) d.high
  inner : Active (Measure.lower p) d.low
  outer : Active (Measure.lower p) c.M
  he : ChamberLeft.Pressure.e (lower p) c.M ∈ Ioo 0 1
  bottom : d.low < c.M
  force : Restoring (drag p) (force p) c.h
  wings : Wings d.low c.M (Regular.pair upper.datum hp)
    (Ray.pair (c.branch 1 (by norm_num)) (c.branch (-1) (by norm_num)) hp he)

theorem link (u : ChamberLeft.Sink p)
    (hr : ReturnAt p.field Γ P r) (hn : deriv P r = 1)
    (hc : ∀ z ∈ Γ, z.2 ∈ Ioo (p.A-c.M) (p.A+c.h))
    (hi : ∀ y ∈ Ioo p.A (p.A+c.h), p.R y < 0)
    (lo : ∀ t ∈ Ioo 0 c.M, 0 < p.R (p.A-t) → ∀ x ∈ Icc t c.M, 0 < p.R (p.A-x))
    (hf : ∀ y ∈ Ioo p.A (p.A+c.h), slope p y ≤ 0) : Nonempty (Data Γ c) := by
  have hΓ : Γ ⊆ upperHalfPlane := fun z hz => (sub_pos.mpr c.positive).trans (hc z hz).1
  obtain ⟨L,d,w,he,hg⟩ := ChamberRight.both u hΓ hr hn
  have hlow : p.A-d.low=d.y d.a := by unfold TwoArcs.low TwoArcs.lo; ring
  have hhigh : p.A+d.high=d.y d.b := by unfold TwoArcs.high TwoArcs.hi; ring
  have hs (t : ℝ) : d.y t ∈ Ioo (p.A-c.M) (p.A+c.h) := hc _ (he ▸ mem_range_self t)
  have hm : d.low < c.M := by linarith only [hlow,(hs d.a).1]
  have hl : d.high < c.h := by linarith only [hhigh,(hs d.b).2]
  have hh : 0 < p.R (p.A-d.low) := by rw [hlow]; exact d.bottom
  have hM := lo _ ⟨d.lower_return.pos,hm⟩ hh
  obtain ⟨hv,hw⟩ := hg c hl hm hi hM hf
  have hd := (d.paired_shots u.range).2.1
  exact ⟨⟨u.range,L,d,he,w,hd,u.enlarge hd hm.le c.positive hM,hv,hm,restoring u hi hf,hw⟩⟩

theorem positive_link (hp : p.indefinite) {m : Plane} (hm : p.field.attractingFocus m)
    (hy : 0 < m.2) (hΓ : Γ ∈ p.field.nest m) (hr : ReturnAt p.field Γ P r) (hn : deriv P r = 1)
    (hc : ∀ z ∈ Γ, z.2 ∈ Ioo (p.A-c.M) (p.A+c.h)) : Nonempty (Data Γ c) := by
  have hu := (ChamberHigh.indefinite_sink hp hm hy hΓ hr hn.le).1
  have hC := hp.2.1
  exact link (Positive.sink hu) hr hn hc (fun _ hx => Positive.high hu hC c.saddle hx)
    (fun _ ht h₀ _ hx => Positive.low hu hC ht.1 c.positive h₀ hx)
    (fun _ hx => (Positive.slope_bound hu hx.1).le.trans
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Positive.sink hu).kpos.le) hC.le))

theorem negative_link (hA : 0 < p.A) (hl : -1/2 < p.q) (hh : p.q < 0) (ht : 0 ≤ p.θ) (hα : 0 < p.α)
    (hr : ReturnAt p.field Γ P r) (hn : deriv P r = 1)
    (hc : ∀ z ∈ Γ, z.2 ∈ Ioo (p.A-c.M) (p.A+c.h)) : Nonempty (Data Γ c) := by
  have hΓ : Γ ⊆ upperHalfPlane := fun z hz => (sub_pos.mpr c.positive).trans (hc z hz).1
  have hu := Negative.coefficients hA hl hh ht hα hΓ hr hn
  exact link (Negative.sink hu) hr hn hc (fun _ hx => Negative.high hu c hx)
    (fun _ h₀ hv _ hx => Negative.low hu c h₀.1 hv hx)
    (fun _ hx => (Negative.slope_bound hu hx.1).le)

theorem inner_fall {a : Perko.Chart} {s : Side a} {h : ℝ} (u : Active s h) :
    StrictAntiOn (Interior.G s h) (Ico 0 h) := by
  apply strictAntiOn_of_deriv_neg (convex_Ico _ _)
    (fun t ht => (Interior.derivG u ht).continuousAt.continuousWithinAt)
  rw [interior_Ico]
  intro x hx
  have hm := Ioo_subset_Ico_self hx
  have hw := u.cut hm
  have hh := hw.datum.v.energy_bounds
  rw [hw.index.M_eq] at hh
  have hE := ChamberLeft.invpos (hh.1.trans hh.2)
  have hN := ChamberLeft.invpos hh.1
  have hd := Interior.margin u hm
  have hp : 0 < Interior.pressure s h x :=
    add_pos (div_pos hN hd) (div_pos (mul_pos (Real.exp_pos _) hE) hd)
  rw [(Interior.derivG u hm).deriv]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (neg_neg_of_pos (u.damping _ (Ioo_subset_Ioc_self hx))) (Interior.positive u hm)) hp

namespace Wing
variable {i o : ℝ → ℝ} {m M n : ℝ}
/-- Use zero outside the projection and at the turns. -/
def pack (h : 0 < m) (hl : m < n) (hn : n ≤ M) (h₀ : i 0=1) (h₁ : o 0=1)
    (ic : ContinuousOn (clip i m) (Icc 0 m)) (oc : ContinuousOn o (Ico 0 M))
    (ip : ∀ x ∈ Ico 0 m, 0 < i x) (op : ∀ x ∈ Ico 0 n, 0 < o x)
    (hf : AntitoneOn i (Ico 0 m)) (hr : StrictMonoOn (fun t => o t/i t) (Ico 0 m)) : Wing m n where
  i := clip i m
  o := clip o M
  mpos := h
  farther := hl
  initial := by rw [clip_pos h,clip_pos ((h.trans hl).trans_le hn),h₀,h₁]; exact ⟨rfl,rfl⟩
  ic := ic
  oc := (oc.mono (fun _ hx => ⟨hx.1,(hx.2.trans_lt hl).trans_le hn⟩)).congr
    (fun t ht => clip_pos ((ht.2.trans_lt hl).trans_le hn))
  ip x hx := by rw [clip_pos hx.2]; exact ip _ hx
  iz _ hx := clip_end hx
  fall x hx y hy hh := by rw [clip_pos hx.2,clip_pos hy.2]; exact hf hx hy hh
  op _ hx := by rw [clip_pos (hx.2.trans_le hn)]; exact op _ hx
  rise x hx y hy hh := by
    change clip o M x/clip i m x<clip o M y/clip i m y
    rw [clip_pos hx.2,clip_pos hy.2,clip_pos ((hx.2.trans hl).trans_le hn),clip_pos ((hy.2.trans hl).trans_le hn)]
    exact hr hx hy hh

end Wing

namespace Data
variable (u : Data Γ c)
def i := Regular.pair u.upper.datum u.hp
def o := Ray.pair (c.branch 1 (by norm_num)) (c.branch (-1) (by norm_num)) u.hp u.he
def n := u.wings.2.2.choose
theorem switch : u.n ∈ Ioo u.d.high c.h ∧ u.o.G u.n=0 ∧
    (∀ x ∈ Ico 0 u.n, 0 < u.o.G x) ∧ (∀ x ∈ Ioo u.n c.h, u.o.G x < 0) := u.wings.2.2.choose_spec

def left : Wing u.d.low c.M :=
  Wing.pack u.inner.pos u.bottom le_rfl (Interior.normal u.inner) (Interior.normal u.outer)
    (inner_cont u.inner) (fun _ ht => (Interior.derivG u.outer ht).continuousAt.continuousWithinAt)
    (fun _ hx => Interior.positive u.inner hx) (fun _ hx => Interior.positive u.outer hx)
    (inner_fall u.inner).antitoneOn u.wings.1

def right : Wing u.d.high u.n :=
  Wing.pack u.upper.pos u.switch.1.1 u.switch.1.2.le u.i.start u.o.start
    (regular_cont u.upper.datum u.hp) u.o.Gc
    (fun _ hx => Regular.positive u.upper.datum u.hp hx) u.switch.2.2.1
    (u.i.Gfall (u.force.mono (u.switch.1.1.trans u.switch.1.2).le)).antitoneOn u.wings.2.1

def orbit := join p.A (clip (Interior.G (Measure.lower p) u.d.low) u.d.low) (clip u.i.G u.d.high)
def loop := join p.A (clip (Interior.G (Measure.lower p) c.M) c.M) (clip u.o.G c.h)
def χ (σ τ y : ℝ) := σ*u.loop y-τ*u.orbit y

theorem difference (σ τ : ℝ) : u.χ σ τ = u.left.difference u.right p.A σ τ := by
  funext y
  unfold χ orbit loop Wing.difference join
  split <;> rfl

def signs (u : Data Γ c) :=
  ∀ σ τ, 0 < σ → (τ ≤ σ → OneSwitch (p.A+u.n) (u.χ σ τ)) ∧
      (σ < τ → ThreeSwitches p.A (p.A+u.n) (u.χ σ τ))

theorem pattern : u.signs := by
  intro σ τ hσ
  rw [u.difference]
  apply u.left.pattern u.right c.positive (fun _ hx => clip_end hx) _ _ hσ
  · change clip u.o.G c.h u.n=0
    rw [clip_pos u.switch.1.2,u.switch.2.1]
  intro x hx
  change clip u.o.G c.h x ≤ 0
  rcases lt_or_ge x c.h with hl|hl
  · rw [clip_pos hl]; exact (u.switch.2.2.2 _ ⟨hx,hl⟩).le
  rw [clip_end hl]

end Data

/-- One physical neutral cycle in a strong upper sink nest and
one physical enclosing saddle trajectory. The section normalizations
of the two weights are arbitrary positive constants. -/
theorem positive (hp : p.indefinite) {m : Plane} (hm : p.field.attractingFocus m)
    (hy : 0 < m.2) (hΓ : Γ ∈ p.field.nest m) (hr : ReturnAt p.field Γ P r) (hn : deriv P r = 1)
    (c : Homoclinic p) (hc : ∀ z ∈ Γ, z.2 ∈ Ioo (p.A-c.M) (p.A+c.h)) :
    ∃ u : Data Γ c, u.signs := by
  obtain ⟨u⟩ := positive_link hp hm hy hΓ hr hn hc
  exact ⟨u,u.pattern⟩

theorem negative (hA : 0 < p.A) (hl : -1/2 < p.q) (hh : p.q < 0) (ht : 0 ≤ p.θ) (hα : 0 < p.α)
    (hr : ReturnAt p.field Γ P r) (hn : deriv P r = 1)
    (c : Homoclinic p) (hc : ∀ z ∈ Γ, z.2 ∈ Ioo (p.A-c.M) (p.A+c.h)) :
    ∃ u : Data Γ c, u.signs := by
  obtain ⟨u⟩ := negative_link hA hl hh ht hα hr hn hc
  exact ⟨u,u.pattern⟩

end

section

open MeasureTheory ChamberLoopBarrier
variable {p : Params} {Γ : Orbit} {P : ℝ → ℝ} {r : ℝ} {c : Homoclinic p}

/-- With zero mass, a terminal switch alone forces a negative
first moment. This also works for the signed negative-index test. -/
theorem OneSwitch.first_negative {q n : ℝ} {w : ℝ → ℝ} (h : OneSwitch n w)
    (hm : IntegrableOn (mass q w) (Ioi 0)) (he : (∫ y in Ioi 0, mass q w y) = 0)
    (hf : IntegrableOn (first q w) (Ioi 0)) : (∫ y in Ioi 0, first q w y) < 0 := by
  obtain ⟨hp,ht,a,b,ha,hab,hb,hw⟩ := h
  let f := fun y => n*mass q w y-first q w y
  have hi := (hm.const_mul n).sub hf
  have heq : (∫ y in Ioi 0, f y) = -(∫ y in Ioi 0, first q w y) := by
    unfold f
    rw [integral_sub (hm.const_mul n) hf,integral_const_mul,he,mul_zero,zero_sub]
  apply neg_pos.mp
  rw [←heq]
  have hz (y : ℝ) : f y = ChamberLoopBarrier.r q y*((n-y)*w y) := by unfold f first mass; ring
  have hr (y : ℝ) (hy : 0 < y) : 0 < ChamberLoopBarrier.r q y := by unfold ChamberLoopBarrier.r; positivity
  have hn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioi 0)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    change 0 ≤ f y
    rw [hz]
    apply mul_nonneg (hr y hy).le
    rcases le_or_gt y n with hl|hl
    · exact mul_nonneg (sub_nonneg.mpr hl) (hp y ⟨hy,hl⟩)
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hl.le) (ht y hl)
  apply (integral_pos_iff_support_of_nonneg_ae hn hi).mpr
  have hs : Ioo a b ⊆ Function.support f := by
    intro y hy
    change f y ≠ 0
    rw [hz]
    exact (mul_pos (hr y (ha.trans_lt hy.1)) (mul_pos (sub_pos.mpr (hy.2.trans_le hb)) (hw _ hy))).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hs)
  rw [Measure.restrict_apply measurableSet_Ioo,
    inter_eq_left.mpr (show Ioo a b ⊆ Ioi 0 from fun _ h => ha.trans_lt h.1),
    Real.volume_Ioo,ENNReal.ofReal_pos]
  exact sub_pos.mpr hab

namespace Data
variable (u : Data Γ c) {σ τ : ℝ}
theorem center : u.χ σ τ p.A = σ-τ := by rw [u.difference,u.left.section_eq]

theorem switches (hσ : 0 < σ) (hm : IntegrableOn (mass p.q (u.χ σ τ)) (Ioi 0))
    (he : (∫ y in Ioi 0, mass p.q (u.χ σ τ) y) = 0)
    (hf : IntegrableOn (first p.q (u.χ σ τ)) (Ioi 0))
    (hh : 0 ≤ ∫ y in Ioi 0, first p.q (u.χ σ τ) y) :
    ThreeSwitches p.A (p.A+u.n) (u.χ σ τ) := by
  obtain ⟨hi,ho⟩ := u.pattern σ τ hσ
  exact ho (lt_of_not_ge (fun h => ((hi h).first_negative hm he hf).not_ge hh))

theorem highest {z : Plane} (hz : z ∈ Γ) : z.2 < p.A+u.n := by
  let d := u.d
  have hh : z ∈ Set.range u.L.z := u.same.symm ▸ hz
  rw [←d.periodic.image_Icc (sub_pos.mpr (d.ab.trans d.bc)) d.a,show d.a+(d.c-d.a)=d.c by ring] at hh
  obtain ⟨t,ht,rfl⟩ := hh
  have he : d.y t ≤ d.hi := by
    rcases le_total t d.b with hu|hu
    · exact d.rising_mono.monotoneOn ⟨ht.1,hu⟩ ⟨d.ab.le,le_rfl⟩ hu
    exact d.falling_anti.antitoneOn ⟨le_rfl,d.bc.le⟩ ⟨hu,ht.2⟩ hu
  change d.y t < _
  have hn : d.hi-p.A < u.n := u.switch.1.1
  linarith only [he,hn]

/-- Transfer of the large-ordinate bound to the switch itself. -/
theorem far (h : ChamberCoercive.Large p.q p.A) (ht : 0 < p.θ) (ha : 0 < p.α) (hb : 0 < p.β)
    (hr : ReturnAt p.field Γ P r) (hn : deriv P r = 1) :
    16*p.A^2 ≤ p.q*(p.A+u.n)^2 ∧ ChamberLoopBarrier.delta p.q (p.A+u.n) ≤ 2*p.q := by
  have hu : Γ ⊆ upperHalfPlane := by
    rw [←u.same]
    rintro _ ⟨t,rfl⟩
    exact u.d.pos t
  obtain ⟨z,hz,hz'⟩ := (ChamberCoercive.physical h ht ha hb hr hu hn.le).1
  have hh := hz'.trans_lt (u.highest hz)
  have hs := Real.sqrt_pos.mpr h.q0
  have hsq := Real.sq_sqrt h.q0.le
  let n := p.A+u.n
  have hA : 0 < p.A := by linarith only [h.A0]
  have hy : p.A < n := lt_add_of_pos_right _ (u.upper.pos.trans u.switch.1.1)
  have hp := hA.trans hy
  have hw : 4*p.A < n*Real.sqrt p.q := (div_lt_iff₀ hs).mp hh
  have h₁ := pow_lt_pow_left₀ hw (by positivity) (by norm_num : 2 ≠ 0)
  rw [mul_pow,mul_pow,hsq] at h₁
  have h₂ := h.Am
  unfold ChamberCoercive.m ChamberCoercive.k at h₂
  have h₃ : 1 ≤ 2*p.q*(1+n) := by
    have hm : (1-p.q)/p.q ≤ n := by linarith only [h₂,hy,hp]
    have hh' := (div_le_iff₀ h.q0).mp hm
    linarith only [hh']
  refine ⟨by change 16*p.A^2 ≤ p.q*n^2; linarith only [h₁],?_⟩
  change ChamberLoopBarrier.delta p.q n ≤ _
  apply sub_nonneg.mp
  rw [show 2*p.q-ChamberLoopBarrier.delta p.q n=n*(2*p.q*(1+n)-1)/(1+n)^2 by
    unfold ChamberLoopBarrier.delta; field_simp; ring]
  exact div_nonneg (mul_nonneg hp.le (sub_nonneg.mpr h₃)) (sq_nonneg _)

theorem mixture (h : ChamberCoercive.Large p.q p.A) (ht : 0 < p.θ)
    (hr : ReturnAt p.field Γ P r) (hn : deriv P r=1) (hσ : 0 < σ)
    (hm : Moments p.q p.A (u.χ σ τ)) (hb : Pressure p.q p.A p.α p.β p.θ (u.χ σ τ)) :
    ∃ t ∈ Icc (0:ℝ) 2, 0 < (∫ y in Ioi 0, moment p.q (u.χ σ τ) y) +
      t*(∫ y in Ioi 0, pole p.q p.A (u.χ σ τ) y) := by
  obtain ⟨hf,hd⟩ := u.far h ht hb.apos hb.bpos hr hn
  obtain ⟨hh,hg⟩ := u.pattern σ τ hσ
  rcases le_or_gt τ σ with he|he
  · obtain ⟨hp,hl,a,b,ha,hab,hbb,hpos⟩ := hh he
    have hv := single_switch hm h.q0 ((ha.trans_lt hab).trans_le hbb) hd hp hl ha hab hbb hpos
    exact ⟨0,by norm_num,by simpa only [zero_mul,add_zero] using hv⟩
  obtain ⟨l,L,hw,hn',hp,hl⟩ := hg he
  obtain ⟨hu,hb',hv⟩ := finite_loop hm hw hb hn' hf hp hl
  exact ⟨_,⟨hu.le,hb'⟩,hv⟩
end Data

end

section

open ChamberAscent
namespace Data
variable {p : Params} {Γ : Orbit} {c : Homoclinic p} (u : Data Γ c) {σ τ : ℝ}

theorem ascent (hs : 0 < σ) : Pattern p.A (p.A+u.n) (u.χ σ τ) := by
  obtain ⟨hi,ho⟩ := u.pattern σ τ hs
  rcases le_or_gt τ σ with hl|hl
  · obtain ⟨h₁,h₂,h₃⟩ := hi hl
    exact ⟨h₂,.inl ⟨h₁,h₃⟩⟩
  obtain ⟨l,L,hg,hr,h₁,h₂⟩ := ho hl
  exact ⟨h₂,.inr ⟨l,L,hg,hr,h₁⟩⟩

theorem scaled (hs : 0 < σ) :
    OneSwitch (p.A+u.n) (fun y => σ*u.loop y) ∧
    ∀ x y, 0 < x → 0 < y → Pattern p.A (p.A+u.n)
      (combo (fun z => σ*u.loop z) (fun z => τ*u.orbit z) x y) := by
  have he : u.χ σ 0 = fun y => σ*u.loop y := by ext; simp [χ]
  refine ⟨he ▸ (u.pattern σ 0 hs).1 hs.le,fun x y hx _ => ?_⟩
  have hh : combo (fun z => σ*u.loop z) (fun z => τ*u.orbit z) x y = u.χ (x*σ) (y*τ) := by
    funext z
    unfold combo χ
    ring
  rw [hh]
  exact u.ascent (mul_pos hx hs)

/-- The signed-pattern hypotheses of the simultaneous variation test
follow from the geometry. The moments and pressure identities remain
analytic input here. -/
theorem simultaneous {v μ e T m d S : ℝ} (hs : 0 < σ)
    (hw : Wall p.q p.A p.α p.β p.θ v)
    (di : Row p.q p.A (fun y => τ*u.orbit y) 1 μ e T)
    (do' : Row p.q p.A (fun y => σ*u.loop y) 1 m d S)
    (hi : Identity p.q p.A p.α p.β p.θ 1 μ e T) (ho : Identity p.q p.A p.α p.β p.θ 1 m d S)
    (hT : Kv p.q p.A v < T) (hS : Kv p.q p.A v < S) (hμ : 0 < μ)
    (b₀ c₀ : ℝ) (hc : 0 < c₀) :
    let bi := b₀+c₀*T
    let bo := b₀+c₀*S
    let bn := b₀+c₀*Kv p.q p.A v
    det bi bo bn μ m v < 0 ∧
    ∃ s : ℝ, 0 < s ∧ ∀ z : ℝ, |z| < s → ∃ t j : ℝ,
      -bi+t*μ+j=0 ∧ 0 < -bo+t*m+j ∧ -bn-t*v+j=z := by
  obtain ⟨⟨hu,hv,a,b,ha,hab,hb,hp⟩,h⟩ := u.scaled (τ := τ) hs
  exact ChamberAscent.simultaneous hw di do' hi ho hT hS hμ
    (lt_add_of_pos_right _ (u.upper.pos.trans u.switch.1.1)) hu hv ha hab hb hp h b₀ c₀ hc

end Data

end

end ChamberLoopGeometry
