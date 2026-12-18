/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Local copy of ChamberLeftClock.lean from the manuscript archive.
   Only imports have been renamed. -/
import FourCycles.BarrierPhase
import FourCycles.SaddleShot
import FourCycles.SaddleRayCurve
import FourCycles.ShotExtend
import FourCycles.AffineTravel
import FourCycles.SlideCut

/-!
Remaining-duration estimates on a physical left excursion, with
propagation from a matched neutral orbit to larger turn coordinates.
The derivatives here are in the regular row coordinate x. Its derivative
with respect to minus height is -1/a away from the launch.
-/

open Set Filter FourCycles
open scoped Topology ContDiff
noncomputable section
namespace ChamberLeft
open Response

def P (N S e : ℝ) := (N-S)*(S^2+e*N^2)/(N+S)

/- State variables at fixed launch label and variable row. -/
namespace Row
open Flight
variable (f g : Family)

def v (f : Family) (p : Plane) := 1 / speed f p
def e (p : Plane) := D g p/D f p
def rate (p : Plane) := (A f p-A g p)/D f p
def U (p : Plane) := rate f g p + P (v g p) (v f p) (e f g p)
def Z (p : Plane) := U f g p * D f p
def R (p : Plane) := e f g p*v g p/v f p

variable {f g} {a b : ℝ → ℝ} {p : Plane}

theorem vd (h : Law f a b p) : HasDerivAt (fun x => v f (p.1,x))
    (-a p.2*(v f p)^2-b p.2*(v f p)^3) p.2 := by
  have hp := h.positive.ne'
  have hd := ((h.kinetic.const_mul 2).sqrt (mul_ne_zero two_ne_zero h.pos.ne'))
  refine ((hasDerivAt_const _ 1).fun_div hd hp).congr_deriv ?_
  change (0*speed f p - 1*(2*(a p.2*speed f p+b p.2)/(2*speed f p)))/(speed f p)^2 = _
  unfold v
  field_simp
  ring

variable (h : Branches f g a b p)
include h

theorem order : 0 < v f p ∧ v f p < v g p :=
  ⟨one_div_pos.mpr h.left.positive,one_div_lt_one_div_of_lt h.speeds.1 h.speeds.2⟩

theorem epos : 0 < e f g p := div_pos h.dg h.df

theorem e_eq : e f g p = Real.exp (-remaining f g p) := by
  rw [Real.exp_neg,h.exponential,inv_div]
  rfl

theorem Ppos : 0 < P (v g p) (v f p) (e f g p) := by
  have hs := (order h).1
  have hn := hs.trans (order h).2
  have hh := sub_pos.mpr (order h).2
  have he := epos h
  unfold P
  positivity

theorem ed : HasDerivAt (fun x => e f g (p.1,x)) (a p.2*e f g p*(v g p+v f p)) p.2 := by
  refine (h.right.label.fun_div h.left.label h.df.ne').congr_deriv ?_
  have hd := h.df.ne'
  simp only [Pi.neg_apply,e,v,Prod.mk.eta]
  field_simp
  ring

/-- The rate is the derivative of remaining time in launch label divided
by the launch-label derivative of the current outgoing kinetic energy. -/
theorem label : HasDerivAt (fun x => remaining f g (x,p.2)) (D f p*rate f g p) p.1 := by
  have hf := h.df.ne'
  have hg := h.dg.ne'
  refine (((derivative_D (smooth_D h.left.smooth)).fun_div
    (derivative_D (smooth_D h.right.smooth)) hg).log (div_ne_zero hf hg)).congr_deriv ?_
  dsimp [rate,A]
  field_simp

theorem rate_d : HasDerivAt (fun x => rate f g (p.1,x))
    (a p.2*(v f p*rate f g p+(v f p)^3+e f g p*(v g p)^3)) p.2 := by
  have hf := h.df.ne'
  refine (((h.left.logarithmic hf).sub (h.right.logarithmic h.dg.ne')).fun_div
    h.left.label hf).congr_deriv ?_
  have hp := h.left.positive.ne'
  have hn := h.right.positive.ne'
  simp only [Pi.neg_apply,Pi.sub_apply,Prod.mk.eta,v,rate,e]
  field_simp
  ring

theorem U_d : HasDerivAt (fun x => U f g (p.1,x))
    (a p.2*v f p*U f g p - 2*b p.2*(v g p-v f p)*((v f p)^3+e f g p*(v g p)^3)) p.2 := by
  have hs := vd h.left
  have hn := vd h.right
  have he := ed h
  have hsum := (add_pos ((order h).1.trans (order h).2) (order h).1).ne'
  have hp := ((hn.sub hs).mul ((hs.pow 2).add (he.mul (hn.pow 2)))).div (hn.add hs) hsum
  refine ((rate_d h).add hp).congr_deriv ?_
  dsimp [U,P]
  field_simp
  ring

theorem residual : HasDerivAt (fun x => Z f g (p.1,x))
    (-2*b p.2*D f p*(v g p-v f p)*((v f p)^3+e f g p*(v g p)^3)) p.2 := by
  refine ((U_d h).mul h.left.label).congr_deriv ?_
  dsimp [v]
  ring

theorem R_pos : 0 < R f g p := div_pos (mul_pos (epos h) ((order h).1.trans (order h).2)) (order h).1

theorem R_d : HasDerivAt (fun x => R f g (p.1,x))
    (-b p.2*((v g p)^2-(v f p)^2)*R f g p) p.2 := by
  have hs := (order h).1.ne'
  refine (((ed h).mul (vd h.right)).div (vd h.left) hs).congr_deriv ?_
  dsimp [R]
  field_simp
  ring

end Row

section

variable {c : Perko.Chart} {s : Side c} {M τ : ℝ → ℝ} {E h : ℝ}
  (d : s.Data M τ E h)

theorem t_inside {x : ℝ} (hx : x ∈ Ioo 0 d.v.h) : d.v.t x ∈ Ioo 0 (τ E) := by
  have hm := Ioo_subset_Icc_self hx
  exact ⟨d.v.stop.symm.trans_lt (d.v.decreasing hm (right_mem_Icc.mpr d.v.pos.le) hx.2),
    (d.v.decreasing (left_mem_Icc.mpr d.v.pos.le) hm hx.1).trans_eq d.v.start⟩

theorem sign_T {x : ℝ} (hx : x ∈ Ico 0 d.v.h) (hz : 0 ≤ d.curve.T (d.v.t x)) :
    0 ≤ Row.rate d.v.f d.v.g (E,x) := by
  have k := d.v.branches hx
  change 0 ≤ one d.v.f d.v.g (E,d.v.X (d.v.t x)) at hz
  rw [d.v.XT (Ico_subset_Icc_self hx),one] at hz
  have hh : 0 < scale d.v.f d.v.g (E,x) := by
    unfold scale
    exact div_pos (mul_pos (Real.exp_pos _) (mul_pos two_pos (sub_pos.mpr k.order))) k.df
  exact div_nonneg (nonneg_of_mul_nonneg_left hz hh) k.df.le

theorem nonnegative (hu : d.curve.Upward) {x : ℝ} (hx : x ∈ Ioo 0 d.v.h) (hb : d.v.b x ≤ 0) :
    0 ≤ Row.rate d.v.f d.v.g (E,x) := by
  have hp := t_inside d hx
  have he : 0 ≤ d.curve.σ (d.v.t x) := by
    have hforce : 0 ≤ d.v.force x :=
      div_nonneg (neg_nonneg.mpr hb) (d.v.damping _ (Ioo_subset_Ioc_self hx)).le
    obtain ⟨hn,hs⟩ := d.v.velocities (Ioo_subset_Ioc_self hp)
    have h₁ := hn.trans hs
    change 0 ≤ d.v.σ (d.v.t x)
    rw [Traversal.σ,d.v.XT (Ioo_subset_Icc_self hx)]
    positivity
  exact sign_T d (Ioo_subset_Ico_self hx) (hu.positive d.curve hp he)

theorem toward_turn (hu : d.curve.Upward) {x : ℝ} (hx : x ∈ Ico 0 d.v.h) :
    ∃ y ∈ Ioo x d.v.h, 0 ≤ Row.rate d.v.f d.v.g (E,y) := by
  have hh := d.v.stop.symm.trans_lt
    (d.v.decreasing (Ico_subset_Icc_self hx) (right_mem_Icc.mpr d.v.pos.le) hx.2)
  have hc := d.curve.σlim.eventually (eventually_gt_nhds (show (-1:ℝ)<0 by norm_num))
  obtain ⟨t,ht,hv⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT (lt_min hh zero_lt_one)) hc).exists
  have ht₁ := ht.2.trans_le (min_le_left _ _)
  have hp := (lt_div_iff₀ ht.1).mpr (show 1*t < 1 by linarith only [ht.2.trans_le (min_le_right _ _)])
  have hτ : t ∈ Ioo 0 (τ E) := ⟨ht.1, ht₁.trans_le ((d.v.decreasing.antitoneOn
    (left_mem_Icc.mpr d.v.pos.le) (Ico_subset_Icc_self hx) hx.1).trans_eq d.v.start)⟩
  have hz := d.v.X_interior hτ
  have htx := d.v.TX (Ioo_subset_Icc_self hτ)
  have hy : x < d.v.X t := by
    by_contra! hn
    have h := d.v.decreasing.antitoneOn (Ioo_subset_Icc_self hz) (Ico_subset_Icc_self hx) hn
    rw [htx] at h
    exact ht₁.not_ge h
  exact ⟨d.v.X t,⟨hy,hz.2⟩,sign_T d (Ioo_subset_Ico_self hz) (by
    rw [htx]
    exact hu.positive d.curve hτ (by linarith only [hp,hv]))⟩

/-- At a potentialzero of the bound the signed forcing b is positive.
The multiplier Df supplies the integrating factor up to the launch pole. -/
theorem bound_open (hu : d.curve.Upward)
    {x : ℝ} (hx : x ∈ Ioo 0 d.v.h) : 0 < Row.U d.v.f d.v.g (E,x) := by
  obtain ⟨y,hy,hz⟩ := toward_turn d hu (Ioo_subset_Ico_self hx)
  have hm : Icc x y ⊆ Ico 0 d.v.h := fun _ ht => ⟨hx.1.le.trans ht.1,ht.2.trans_lt hy.2⟩
  let f := fun t => -Row.Z d.v.f d.v.g (E,t)
  have hc (t : ℝ) (ht : t ∈ Icc x y) (he : f t = 0) : 0 < deriv f t := by
    have k := d.v.branches (hm ht)
    have hF : Row.U d.v.f d.v.g (E,t) = 0 :=
      (mul_eq_zero.mp (neg_eq_zero.mp he)).resolve_right k.df.ne'
    have hb : 0 < d.v.b t := by
      have ht' := hx.1.trans_le ht.1
      by_contra! hb
      have h' := nonnegative d hu ⟨ht',(hm ht).2⟩ hb
      exact (add_pos_of_nonneg_of_pos h' (Row.Ppos k)).ne' hF
    have h₁ := (Row.order k).1
    have h₂ := h₁.trans (Row.order k).2
    have h₃ := sub_pos.mpr (Row.order k).2
    have h₄ := Row.epos k
    have h₅ := k.df
    rw [(show HasDerivAt f _ t from (Row.residual k).neg).deriv]
    dsimp only
    rw [neg_mul,neg_mul,neg_mul,neg_mul,neg_neg]
    positivity
  by_contra! h
  have hi := Excursion.upcross (f := f) hy.1
    (fun t ht => (Row.residual (d.v.branches (hm ht))).neg.differentiableAt) hc
    (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg h (d.v.branches (Ioo_subset_Ico_self hx)).df.le))
  have k := d.v.branches (hm ⟨hy.1.le,le_rfl⟩)
  exact hi.not_ge (neg_nonpos.mpr (mul_pos (add_pos_of_nonneg_of_pos hz (Row.Ppos k)) k.df).le)

theorem bound_closed (hu : d.curve.Upward) {x : ℝ} (hx : x ∈ Ico 0 d.v.h) :
    0 < Row.U d.v.f d.v.g (E,x) := by
  rcases hx.1.eq_or_lt with rfl|hp
  swap; exact bound_open d hu ⟨hp,hx.2⟩
  by_contra! he
  have k := d.v.branches hx
  have hz : Row.rate d.v.f d.v.g (E,0) < 0 := by
    unfold Row.U at he
    linarith only [he,Row.Ppos k]
  have hw := (Row.rate_d k).continuousAt.eventually_lt_const hz
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp hw
  obtain ⟨y,hy,hy'⟩ := exists_between (lt_min hε d.v.pos)
  have ha := hy'.trans_le (min_le_left _ _)
  have hb := hy'.trans_le (min_le_right _ _)
  let f := fun t => Row.Z d.v.f d.v.g (E,t)
  have hf (t : ℝ) (ht : t ∈ Icc 0 y) := Row.residual (d.v.branches ⟨ht.1,ht.2.trans_lt hb⟩)
  have hd : StrictAntiOn f (Icc 0 y) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro t ht
    have hr : Row.rate d.v.f d.v.g (E,t) < 0 := hs (by simpa [Real.dist_eq,abs_of_pos ht.1] using ht.2.trans ha)
    have ht' : t ∈ Ioo 0 d.v.h := ⟨ht.1,ht.2.trans hb⟩
    have hv : 0 < d.v.b t := lt_of_not_ge (fun h => hr.not_ge (nonnegative d hu ht' h))
    have h' := d.v.branches (Ioo_subset_Ico_self ht')
    have h₁ := (Row.order h').1
    have h₂ := h₁.trans (Row.order h').2
    have h₃ := sub_pos.mpr (Row.order h').2
    have h₄ := Row.epos h'
    have h₅ := h'.df
    rw [(hf t (Ioo_subset_Icc_self ht)).deriv]
    dsimp only
    rw [neg_mul,neg_mul,neg_mul,neg_mul,neg_lt_zero]
    positivity
  have hv := hd ⟨le_rfl,hy.le⟩ ⟨hy.le,le_rfl⟩ hy
  have hp : 0 < f y := mul_pos (bound_open d hu ⟨hy,hb⟩) (d.v.branches ⟨hy.le,hb⟩).df
  exact (hp.trans hv).not_ge (mul_nonpos_of_nonpos_of_nonneg he k.df.le)

end

section

structure Sink (p : Params) : Prop where
  A : 0 < p.A
  lo : -1/2 < p.q
  hi : p.q < 1
  nz : p.q ≠ 0
  theta : 0 ≤ p.θ
  alpha : 0 < p.α
  beta : 0 ≤ p.β

namespace Sink
open Saddle
variable {p : Params} (h : Sink p)
include h

theorem kpos : 0 < p.k := sub_pos.mpr h.hi
theorem range : p.saddleRange := ⟨h.A,h.kpos.ne',h.nz,by linarith only [h.lo]⟩
theorem ne : p.q ≠ -1 := by linarith only [h.lo]
theorem gamma : p.γ < 1/4 := by
  have hh : 0 < 1+2*p.q := by linarith only [h.lo]
  have hg : p.γ = p.q*(1+p.q)/(1+2*p.q)^2 := by
    unfold Params.γ Params.t
    rw [inv_pow,div_eq_mul_inv]
  rw [hg,div_lt_iff₀ (pow_pos hh 2)]
  linarith

theorem rneg : p.R p.A < 0 := neg_pos.mp ((div_pos_iff_of_pos_right
  (by linarith only [h.A] : 0 < 1+p.A)).mp h.alpha)

omit h
def factor (p : Params) (y : ℝ) := (y/(1+y))^2/(p.A-y)
def bracket (p : Params) (y : ℝ) := p.k*p.θ*(1+y)+p.β*(p.q-1/(1+y))+
  p.α*(1+y)*(p.k+y/(p.A-y))/(p.A-y)

theorem form {y : ℝ} (hy : y ∈ Ioo 0 p.A) :
    slope p y = p.γ+factor p y*bracket p y := by
  have hs := (S_pos p hy.1).ne'
  have h₁ := sub_pos.mpr hy.2
  have h₂ := sub_neg.mpr hy.2
  have hp := hy.1
  unfold Saddle.slope regularD Sd Jd poleD heightD factor bracket Params.k
  rw [show y-p.A = -(p.A-y) by ring]
  field_simp
  ring

include h
theorem rises {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < p.A)
    (hs : p.γ ≤ slope p x) : slope p x < slope p y := by
  have hp := hx.trans hxy
  have hm := hxy.trans hy
  have ha := sub_pos.mpr hm
  have hb := sub_pos.mpr hy
  have hc : 0 < 1+x := by linarith only [hx]
  have hd : 0 < 1+y := by linarith only [hp]
  have h₀ : 0 < factor p x := by unfold factor; positivity
  have he : x/(1+x) ≤ y/(1+y) := (div_le_div_iff₀ hc hd).mpr (by linarith only [hxy])
  have h₁ : factor p x ≤ factor p y := by
    unfold factor
    gcongr
  have hk := h.kpos
  have hk' := h.theta
  have hq := h.alpha
  have hq' := h.beta
  have hw : bracket p x < bracket p y := by
    unfold bracket
    apply add_lt_add_of_le_of_lt
    · gcongr
    have hh : (p.k+x/(p.A-x))/(p.A-x) ≤ (p.k+y/(p.A-y))/(p.A-y) := by gcongr
    rw [mul_div_assoc,mul_div_assoc]
    exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (by linarith only [hxy]) hq)
      (by positivity)).trans_le (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [form ⟨hx,hm⟩] at hs ⊢
  rw [form ⟨hp,hy⟩]
  have h₂ : 0 ≤ bracket p x := nonneg_of_mul_nonneg_right (by linarith only [hs]) h₀
  linarith only [mul_lt_mul_of_pos_left hw h₀,mul_le_mul_of_nonneg_right h₁ (h₂.trans hw.le)]

end Sink

end

section

open Saddle Slide

namespace Sink
variable {p : Params} (h : Sink p)
variable {s : Side (chart p).back} {M τ : ℝ → ℝ} {E b : ℝ} (d : s.Data M τ E b)
  (he : s.e = -1) (hk : s.k = 1) (hm : s.m ≤ p.A) (hy : 0 < s.y d.v.h)

include he hm hy in
theorem section_pos {x : ℝ} (hx : x ∈ Ioo 0 d.v.h) : s.y x ∈ Ioo 0 p.A := by
  unfold Side.y at hy ⊢
  rw [he] at hy ⊢
  constructor <;> linarith only [hy,hm,hx.1,hx.2]

include h hk in
theorem shift_input {t : ℝ} (ht : t ∈ Ioo 0 (τ E)) (hy : d.y t ∈ Ioo 0 p.A) :
    d.curve.input t = Saddle.slope p (d.y t) := by
  let x := d.v.X t
  have hx : s.y x ∈ Ioo 0 p.A := hy
  have hf : d.v.force =ᶠ[𝓝 x] W p ∘ s.y := by
    filter_upwards [(row_deriv s x).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hx)] with y hp
    exact Measure.force d h.range hk hp.1 hp.2.ne
  have hh := (W_deriv_all p h.range h.ne hx.1 hx.2.ne).comp x (row_deriv s x)
  have hr : deriv d.v.force x = Saddle.slope p (s.y x)*d.v.a x := by
    rw [hf.deriv_eq,hh.deriv,Measure.drag d h.range hk hx.1]
    ring
  change deriv d.v.force x/d.v.a x = Saddle.slope p (s.y x)
  rw [hr,mul_div_cancel_right₀ _ (d.v.damping _ (Ioo_subset_Ioc_self (d.v.X_interior ht))).ne']

include h he hk hm hy in
theorem shift_upward : d.curve.Upward := by
  intro r t hs hst ht c hc hi
  have h₁ : r ∈ Ioo 0 (τ E) := ⟨hs,hst.trans ht⟩
  have h₂ : t ∈ Ioo 0 (τ E) := ⟨hs.trans hst,ht⟩
  have h₁' := Ioo_subset_Icc_self h₁
  have h₂' := Ioo_subset_Icc_self h₂
  have hp : d.y r ∈ Ioo 0 p.A := section_pos d he hm hy (d.v.X_interior h₁)
  have hd : d.y t ∈ Ioo 0 p.A := section_pos d he hm hy (d.v.X_interior h₂)
  rw [h.shift_input d hk h₁ hp] at hi
  rw [h.shift_input d hk h₂ hd]
  have hv : d.y r < d.y t := by
    by_contra! hb
    unfold Side.Data.y Side.y at hb
    rw [he] at hb
    have hh := d.v.decreasing.antitoneOn (d.v.X_mem h₁') (d.v.X_mem h₂') (by linarith only [hb])
    rw [d.v.TX h₂',d.v.TX h₁'] at hh
    exact hst.not_ge hh
  exact (hi.trans (h.rises hp.1 hv hd.2 ((h.gamma.le.trans hc).trans hi.le))).le

include h in
theorem cut_upward {l u : ℝ} (a : Active (Measure.lower p) l) (hu : u ∈ Ico 0 l) :
    (a.cut hu).datum.curve.Upward :=
  h.shift_upward (a.cut hu).datum rfl rfl (by change p.A + -1*u ≤ p.A; linarith only [hu.1])
    (by rw [(a.cut hu).datum.height]; exact (a.cut hu).high)

end Sink

end

section

variable {c : Perko.Chart} {s : Side c} {M τ : ℝ → ℝ} {E h : ℝ}
  (d : s.Data M τ E h)

def rho (x : ℝ) := Real.exp (-d.v.t x)*(1+d.v.z (d.v.t x))/(1-d.v.z (d.v.t x))

theorem rho_eq {x : ℝ} (hx : x ∈ Ico 0 d.v.h) :
    rho d x = Row.R d.v.f d.v.g (E,x) := by
  have k := d.v.branches hx
  rw [Row.R,Row.e_eq k,←d.v.t_eq hx,rho,Traversal.z,d.v.XT (Ico_subset_Icc_self hx),Response.ratio,z]
  have hp := k.left.positive
  have hn := k.right.positive
  have hsum : 0 < speed d.v.f (E,x) + speed d.v.g (E,x) := add_pos hp hn
  have hm : (speed d.v.f (E,x)+speed d.v.g (E,x)) -
      (speed d.v.f (E,x)-speed d.v.g (E,x)) ≠ 0 := by linarith only [hn]
  unfold Row.v
  field_simp
  ring

theorem rho_stop : rho d d.v.h = 1 := by
  simp [rho,d.v.stop,d.v.z_eq,d.v.speed_stop.1,d.v.speed_stop.2]

theorem rho_cont : ContinuousOn (rho d) (Icc 0 d.v.h) := by
  have hc : MapsTo d.v.t (Icc 0 d.v.h) (Icc 0 (τ E)) := by
    intro x hx
    exact ⟨d.v.stop.symm.trans_le (d.v.decreasing.antitoneOn hx
      (right_mem_Icc.mpr d.v.pos.le) hx.2), (d.v.decreasing.antitoneOn
      (left_mem_Icc.mpr d.v.pos.le) hx hx.1).trans_eq d.v.start⟩
  have hh := d.zcont.comp d.v.cont hc
  have hn (x : ℝ) (hx : x ∈ Icc 0 d.v.h) : 1-d.v.z (d.v.t x) ≠ 0 := by
    rcases (hc hx).1.eq_or_lt with he|he
    · simp [←he,d.v.z_eq,d.v.speed_stop.1,d.v.speed_stop.2]
    exact (sub_pos.mpr (d.curve.zmem _ ⟨he,(hc hx).2⟩).2).ne'
  exact ((Real.continuous_exp.comp_continuousOn d.v.cont.neg).mul (continuousOn_const.add hh)).div
    (continuousOn_const.sub hh) hn

theorem rho_diff {x : ℝ} (hx : x ∈ Ioo 0 d.v.h) :
    ∃ k > (0:ℝ), HasDerivAt (rho d) (-d.v.b x*k) x := by
  have v := d.v.branches (Ioo_subset_Ico_self hx)
  have he : rho d =ᶠ[𝓝 x] fun y => Row.R d.v.f d.v.g (E,y) :=
    (show ∀ᶠ y in 𝓝 x, y ∈ Ioo 0 d.v.h from isOpen_Ioo.mem_nhds hx).mono
      (fun y hy => rho_eq d (Ioo_subset_Ico_self hy))
  have hh : 0 < (Row.v d.v.g (E,x))^2-(Row.v d.v.f (E,x))^2 :=
    sub_pos.mpr (pow_lt_pow_left₀ (Row.order v).2 (Row.order v).1.le (by decide))
  exact ⟨_,mul_pos hh (Row.R_pos v),((Row.R_d v).congr_of_eventuallyEq he).congr_deriv (by ring)⟩

theorem right {x : ℝ} (hx : x ∈ Ico 0 d.v.h) (hb : ∀ y ∈ Ioo x d.v.h, d.v.b y < 0) :
    Row.R d.v.f d.v.g (E,x) < 1 := by
  have hm : StrictMonoOn (rho d) (Icc x d.v.h) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) ((rho_cont d).mono (Icc_subset_Icc_left hx.1))
    rw [interior_Icc]
    intro y hy
    obtain ⟨k,hk,hder⟩ := rho_diff d ⟨hx.1.trans_lt hy.1,hy.2⟩
    rw [hder.deriv]
    exact mul_pos (neg_pos.mpr (hb _ hy)) hk
  have hu := hm ⟨le_rfl,hx.2.le⟩ ⟨hx.2.le,le_rfl⟩ hx.2
  rwa [rho_eq d hx,rho_stop] at hu

def falls (b : ℝ → ℝ) (h : ℝ) : Prop :=
  ∀ x y, 0 < x → x < y → y < h → b x < 0 → b y < 0

end

section

variable {c : Perko.Chart} {s : Side c} {M τ : ℝ → ℝ} {E h : ℝ}
  (d : s.Data M τ E h)

def invspeed (E : ℝ) := 1/Real.sqrt (2*E)
def ratio (M τ : ℝ → ℝ) (E : ℝ) := Real.exp (-τ E)*invspeed (M E)/invspeed E

theorem initial : Row.v d.v.f (E,0) = invspeed E ∧ Row.v d.v.g (E,0) = invspeed (M E) ∧
    Row.e d.v.f d.v.g (E,0) = Real.exp (-τ E) ∧ Row.rate d.v.f d.v.g (E,0) = deriv τ E := by
  have hx : 0 ∈ Ico 0 d.v.h := left_mem_Ico.mpr d.v.pos
  have k := d.v.branches hx
  have hf : (fun u => d.v.f (u,0)) =ᶠ[𝓝 E] id := d.v.initial
  have hg : (fun u => d.v.g (u,0)) =ᶠ[𝓝 E] M := d.v.final
  have h₁ : d.v.f (E,0) = E := hf.eq_of_nhds
  have h₂ : d.v.g (E,0) = M E := hg.eq_of_nhds
  refine ⟨by rw [Row.v,speed,h₁]; rfl,by rw [Row.v,speed,h₂]; rfl,?_,?_⟩
  · rw [Row.e_eq k,←d.v.t_eq hx,d.v.start]
  have he : (fun x => remaining d.v.f d.v.g (x,0)) =ᶠ[𝓝 E] τ := by
    have hk : ∀ᶠ u in 𝓝 E, Branches d.v.f d.v.g d.v.a d.v.b (u,0) :=
      (continuousAt_id.prodMk continuousAt_const).eventually k.near
    filter_upwards [hf.deriv,hg.deriv,d.v.multiplier,hk] with u hu hw hτ hv
    rw [remaining,←(derivative_D hv.left.smooth).deriv,←(derivative_D hv.right.smooth).deriv]
    change Real.log (deriv (fun x => d.v.f (x,0)) u/deriv (fun x => d.v.g (x,0)) u) = _
    rw [hu,hw,hτ,deriv_id,one_div,←Real.exp_neg,neg_neg,Real.log_exp]
  have hd : D d.v.f (E,0) = 1 := by
    rw [←(derivative_D k.left.smooth).deriv]
    change deriv (fun x => d.v.f (x,0)) E = _
    rw [hf.deriv_eq,deriv_id]
  have hz := ((Row.label k).deriv).symm.trans he.deriv_eq
  rwa [hd,one_mul] at hz

theorem start : Row.R d.v.f d.v.g (E,0) = ratio M τ E := by
  obtain ⟨hp,hn,he,_⟩ := initial d
  rw [Row.R,hp,hn,he,ratio]

theorem launch (hu : d.curve.Upward) :
    -P (invspeed (M E)) (invspeed E) (Real.exp (-τ E)) < deriv τ E := by
  have hz := bound_closed d hu (left_mem_Ico.mpr d.v.pos)
  obtain ⟨hp,hn,he,h₁⟩ := initial d
  rw [Row.U,hp,hn,he,h₁] at hz
  linarith only [hz]

theorem invpos {E : ℝ} (hE : 0 < E) : 0 < invspeed E := by unfold invspeed; positivity

theorem invderiv {E : ℝ} (hE : 0 < E) : HasDerivAt invspeed (-(invspeed E)^3) E := by
  have h₁ : 2*E ≠ 0 := by positivity
  have h₂ : Real.sqrt (2*E) ≠ 0 := by positivity
  refine ((hasDerivAt_const _ 1).fun_div (((hasDerivAt_id' E).const_mul 2).sqrt h₁) h₂).congr_deriv ?_
  unfold invspeed
  field_simp
  ring

include d in
theorem ratio_deriv : HasDerivAt (ratio M τ)
    (ratio M τ E*(-deriv τ E - Real.exp (-τ E)*(invspeed (M E))^2+(invspeed E)^2)) E := by
  have hp := d.v.energy_bounds.1.trans d.v.energy_bounds.2
  have hn := d.v.energy_bounds.1
  have hM : HasDerivAt M (Real.exp (-τ E)) E := by
    have he : (fun x => d.v.g (x,0)) =ᶠ[𝓝 E] M := d.v.final
    rw [←d.v.multiplier.eq_of_nhds]
    exact ((derivative_D (d.v.branches (left_mem_Ico.mpr d.v.pos)).right.smooth).congr_of_eventuallyEq
      he.symm).differentiableAt.hasDerivAt
  have hτ := (d.v.duration.differentiableAt (by norm_num)).hasDerivAt
  have he := (invpos hp).ne'
  refine ((hτ.neg.exp.mul ((invderiv hn).comp E hM)).div (invderiv hp) he).congr_deriv ?_
  dsimp [ratio]
  field_simp
  ring

theorem boundary (hu : d.curve.Upward) (he : ratio M τ E = 1) :
    deriv (ratio M τ) E < 0 := by
  have hp := invpos (d.v.energy_bounds.1.trans d.v.energy_bounds.2)
  have hn := invpos d.v.energy_bounds.1
  have h₀ : Real.exp (-τ E)*invspeed (M E) = invspeed E := (div_eq_one_iff_eq hp.ne').mp he
  have h₁ : P (invspeed (M E)) (invspeed E) (Real.exp (-τ E)) =
      Real.exp (-τ E)*(invspeed (M E))^2-(invspeed E)^2 := by
    unfold P
    apply (div_eq_iff (add_pos hn hp).ne').2
    linear_combination -2*invspeed E*invspeed (M E)*h₀
  have h := launch d hu
  rw [h₁] at h
  rw [(ratio_deriv d).deriv,he,one_mul]
  linarith only [h]

end

section

open Slide
def read (g : Graph) (x : ℝ) : ℝ := Real.exp (-g.duration x)*invspeed (g.N x)/invspeed (g.E x)

variable {c : Perko.Chart} {s : Side c} {a : ℝ}
theorem active_value (h : Active s a) :
    Row.R h.datum.v.f h.datum.v.g ((graph s).E a,0) = read (graph s) a := by
  rw [start h.datum,ratio,h.index.τ_eq,h.index.M_eq,read]

theorem active_derivative (h : Active s a) :
    HasDerivAt (read (graph s))
      (deriv (ratio h.index.M h.index.τ) ((graph s).E a)*deriv (graph s).E a) a := by
  have hd := (ratio_deriv h.datum).differentiableAt.hasDerivAt
  have hm := h.regular.E.differentiableAt.hasDerivAt
  refine (hd.comp a hm).congr_of_eventuallyEq ?_
  filter_upwards [h.index.left] with y hy
  change h.index.i ((graph s).E y) = y at hy
  simp only [Function.comp_apply,ratio,read,Graph.Local.M,Graph.Local.τ,hy]

namespace Sink
open Saddle
variable {p : Params} (h : Sink p)
include h

theorem active_upward {a : ℝ} (u : Active (Measure.lower p) a) : u.datum.curve.Upward :=
  h.shift_upward u.datum rfl rfl le_rfl (by rw [u.datum.height]; exact u.high)

theorem active_boundary {a : ℝ} (u : Active (Measure.lower p) a)
    (he : read (graph (Measure.lower p)) a = 1) : deriv (read (graph (Measure.lower p))) a < 0 := by
  rw [(active_derivative u).deriv]
  apply mul_neg_of_neg_of_pos _ u.regular.e
  apply boundary u.datum (h.active_upward u)
  rw [←start u.datum,active_value u,he]

theorem propagate {a b : ℝ} (hab : a ≤ b)
    (hu : ∀ x ∈ Icc a b, Active (Measure.lower p) x)
    (ha : read (graph (Measure.lower p)) a < 1) : read (graph (Measure.lower p)) b < 1 := by
  rcases hab.eq_or_lt with rfl|hab
  · exact ha
  let g := graph (Measure.lower p)
  have hd (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt (fun y => 1-read g y) (-deriv (read g) x) x :=
    (active_derivative (hu x hx)).differentiableAt.hasDerivAt.const_sub 1
  have hc (x : ℝ) (hx : x ∈ Icc a b) (he : 1-read g x = 0) :
      0 < deriv (fun y => 1-read g y) x := by
    rw [(hd x hx).deriv]
    exact neg_pos.mpr (h.active_boundary (hu x hx) (sub_eq_zero.mp he).symm)
  exact sub_pos.mp (Excursion.upcross (f := fun y => 1-read g y) hab (fun x hx => (hd x hx).differentiableAt) hc (sub_pos.mpr ha).le)

theorem enlarge {a b : ℝ} (u : Active (Measure.lower p) a)
    (hab : a ≤ b) (hb : b < p.A) (hs : ∀ x ∈ Icc a b, 0 < p.R (p.A-x)) :
    Active (Measure.lower p) b := by
  have hr (x : ℝ) (hx : x ∈ Icc a b) :
      (Measure.lower p).e*(chart p).back.R ((Measure.lower p).y x) < 0 := by
    rw [Perko.Chart.back_force,chart_R]
    change -1*p.R (p.A + -1*x) < 0
    simpa only [neg_one_mul,←sub_eq_add_neg,neg_lt_zero] using hs x hx
  have hf : Returning (Measure.lower p) b := ⟨u.pos.trans_le hab,h.A,
    by change 0 < p.A + -1*b; linarith only [hb],hr _ ⟨hab,le_rfl⟩⟩
  exact TwoArcs.active_of_passage h.range rfl rfl hf (u.shots.some.longer u.pos hab hf hr)

theorem right_value {a : ℝ} (u : Active (Measure.upper p) a)
    (hr : ∀ y ∈ Ioc p.A (p.A+a), p.R y < 0) : read (graph (Measure.upper p)) a < 1 := by
  rw [←active_value u]
  apply ChamberLeft.right u.datum (left_mem_Ico.mpr u.datum.v.pos)
  intro x hx
  rw [u.datum.height] at hx
  rw [u.datum.force,Side.b,Perko.Chart.back_force,chart_R]
  have h₁ : (Measure.upper p).y x = p.A+x := by simp [Measure.upper,upperSide,Side.y]
  rw [h₁,show (Measure.upper p).e = 1 from rfl,one_mul]
  have hh : p.R (p.A+x) < 0 := hr _ ⟨lt_add_of_pos_right _ hx.1,by linarith only [hx.2]⟩
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ((Measure.upper p).weight_ne _))
    hh) (add_pos h.A hx.1)

end Sink

end

section

open Slide Saddle
def lowerBound (N S e : ℝ) := (1-e)/(1+e)*(S^2+e*N^2)

structure Estimate (f g : Flight.Family) (p : Plane) : Prop where
  positive : 0 < Row.U f g p
  cap : Row.e f g p*Row.v g p < Row.v f p
  strict : -lowerBound (Row.v g p) (Row.v f p) (Row.e f g p) < Row.rate f g p

theorem strengthen {f g : Flight.Family} {a b : ℝ → ℝ} {p : Plane}
    (k : Branches f g a b p) (hu : 0 < Row.U f g p) (hr : Row.R f g p < 1) :
    Estimate f g p := by
  have he := Row.epos k
  obtain ⟨hs,hh⟩ := Row.order k
  have hn := hs.trans hh
  have h := (div_lt_one hs).mp hr
  have hf : (Row.v g p-Row.v f p)/(Row.v g p+Row.v f p) < (1-Row.e f g p)/(1+Row.e f g p) := by
    apply (div_lt_div_iff₀ (add_pos hn hs) (by positivity)).mpr
    linarith only [h]
  refine ⟨hu,h,?_⟩
  have hv := mul_lt_mul_of_pos_right hf (show 0 < (Row.v f p)^2+Row.e f g p*(Row.v g p)^2 by positivity)
  unfold Row.U P at hu
  unfold lowerBound
  rw [div_mul_eq_mul_div] at hv
  linarith only [hu,hv]

namespace Sink
variable {p : Params} (h : Sink p)

theorem left_forcing {b : ℝ} (u : Active (Measure.lower p) b) {x : ℝ} (hx : x ∈ Icc 0 b) :
    u.datum.v.b x < 0 ↔ 0 < p.R (p.A-x) := by
  rw [u.datum.force,Side.b,Perko.Chart.back_force,chart_R]
  have hi : 0 < (Measure.lower p).y x := u.toReturning.rows _ hx
  have hm := sq_pos_of_ne_zero ((Measure.lower p).weight_ne ((Measure.lower p).y x))
  have he : (Measure.lower p).y x = p.A-x := by simp [Measure.lower,lowerSide,Side.y,sub_eq_add_neg]
  rw [show (Measure.lower p).e = -1 from rfl,neg_one_mul,neg_mul,neg_div,neg_lt_zero,
      div_pos_iff_of_pos_right hi,mul_pos_iff_of_pos_left hm,he]

end Sink

end

section

open Saddle Slide
variable {c : Perko.Chart} {s : Side c} {h : ℝ}

def cut (s : Side c) (h x : ℝ) := read (graph (move s x)) (h-x)
theorem uncut : cut s h 0 = read (graph s) h := by simp [cut]

theorem move_initial (w : Active s h) : ∃ k > (0:ℝ),
    HasDerivAt (cut s h) (-s.b 0*k) 0 := by
  let p := fun u => Slide.speed ((graph (move s u)).E (h-u))
  let n := fun u => Slide.speed ((graph (move s u)).N (h-u))
  let t := fun u => (graph (move s u)).duration (h-u)
  have hp : p 0=Slide.speed ((graph s).E h) := by simp [p]
  have hn : n 0=Slide.speed ((graph s).N h) := by simp [n]
  obtain ⟨h₁,h₂⟩ := w.datum.v.energy_bounds
  rw [w.index.M_eq] at h₁ h₂
  have hN : 0 < n 0 := by rw [hn,Slide.speed]; positivity
  have hS : n 0 < p 0 := by
    rw [hp,hn,Slide.speed,Slide.speed]
    exact Real.sqrt_lt_sqrt (mul_pos two_pos h₁).le (mul_lt_mul_of_pos_left h₂ two_pos)
  have hP := hN.trans hS
  have h₃ := sub_pos.mpr (pow_lt_pow_left₀ hS hN.le (by norm_num : 2 ≠ 0))
  obtain ⟨hs,hh,ht⟩ := w.shots.some.moving w.toReturning w.unit
  rw [←hp] at hs
  rw [←hn] at hh
  rw [←hp,←hn] at ht
  change HasDerivAt p _ 0 at hs
  change HasDerivAt n _ 0 at hh
  change HasDerivAt t _ 0 at ht
  let k := Real.exp (-t 0)*(p 0^2-n 0^2)/(p 0*n 0^3)
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k,hk,?_⟩
  have hfun : cut s h = fun x => Real.exp (-t x)*p x/n x := by
    funext x
    unfold cut read invspeed p n Slide.speed t
    simp only [one_div,div_inv_eq_mul]
    ring
  rw [hfun]
  refine ((ht.neg.exp.mul hs).div hh hN.ne').congr_deriv ?_
  dsimp [k]
  field_simp
  ring

theorem slide_rate (w : Active s h) {x : ℝ} (hx : x ∈ Ico 0 h) :
    ∃ k > (0:ℝ), HasDerivAt (cut s h) (-s.b x*k) x := by
  obtain ⟨k,hk,hd⟩ := move_initial (w.cut hx)
  rw [moved_b,zero_add] at hd
  have hs : cut s h = (cut (move s x) (h-x)) ∘ (fun y => y-x) := by
    funext t
    simp only [cut,Function.comp_apply,move_move,show x+(t-x)=t by ring,show h-x-(t-x)=h-t by ring]
  have h₁ : HasDerivAt (cut (move s x) (h-x)) (-s.b x*k) (x-x) := by rwa [sub_self]
  let q := fun y : ℝ => y-x
  have h₂ : HasDerivAt q 1 x := (hasDerivAt_id' x).sub_const x
  change HasDerivAt _ _ (q x) at h₁
  rw [hs]
  exact ⟨k,hk,by simpa only [mul_one] using! h₁.comp x h₂⟩

/-- Compare *actual* local graphs at translated sections. -/
theorem cut_bound (w : Active s h) (hb : falls s.b h) (hr : read (graph s) h < 1)
    {x : ℝ} (hx : x ∈ Ico 0 h) : cut s h x < 1 := by
  by_cases ha : ∀ y ∈ Ioo 0 x, 0 ≤ s.b y
  · have hh (y : ℝ) (hy : y ∈ Icc 0 x) : DifferentiableAt ℝ (cut s h) y := by
      obtain ⟨_,_,hd⟩ := slide_rate w ⟨hy.1,hy.2.trans_lt hx.2⟩
      exact hd.differentiableAt
    have hc : AntitoneOn (cut s h) (Icc 0 x) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun y hy => (hh _ hy).continuousAt.continuousWithinAt)
        (fun y hy => (hh _ (interior_subset hy)).differentiableWithinAt)
      rw [interior_Icc]
      intro y hy
      obtain ⟨k,hk,hd⟩ := slide_rate w ⟨hy.1.le,hy.2.trans hx.2⟩
      rw [hd.deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ha y hy)) hk.le
    have he := hc ⟨le_rfl,hx.1⟩ ⟨hx.1,le_rfl⟩ hx.1
    rw [uncut] at he
    exact he.trans_lt hr
  push Not at ha
  obtain ⟨y,hy,hh⟩ := ha
  let q := w.cut hx
  unfold cut
  rw [←active_value q]
  apply ChamberLeft.right q.datum (left_mem_Ico.mpr q.datum.v.pos)
  intro t ht
  rw [q.datum.height] at ht
  rw [q.datum.force,moved_b]
  exact hb _ _ hy.1 (by linarith only [hy.2,ht.1]) (by linarith only [ht.2]) hh

end

section

open Slide
namespace Pressure
variable (g : Graph)

def e (x : ℝ) := Real.exp (-g.duration x)
def S (x : ℝ) := invspeed (g.E x)
def N (x : ℝ) := invspeed (g.N x)
def z := g.diff g.duration
def X (x : ℝ) := N g x/(1-e g x)
def Y (x : ℝ) := e g x*S g x/(1-e g x)

structure Control (x : ℝ) : Prop where
  order : 0 < S g x ∧ S g x < N g x
  ratio : e g x*N g x < S g x
  primary : -P (N g x) (S g x) (e g x) < z g x
  lower : -lowerBound (N g x) (S g x) (e g x) < z g x

variable {g} {x : ℝ} {c : Perko.Chart} {s : Side c}

theorem local_diff (h : Active s x) : deriv h.index.τ ((graph s).E x) = z (graph s) x := by
  have he := (h.index.chain h.regular h.regular.τ).eq_of_nhds
  change deriv h.index.τ ((graph s).E x) = z (graph s) (h.index.i ((graph s).E x)) at he
  rwa [h.index.value] at he

theorem of_row (h : Active s x) (hh : Estimate h.datum.v.f h.datum.v.g ((graph s).E x,0)) :
    Control (graph s) x := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := initial h.datum
  rw [h.index.M_eq] at h₂
  rw [h.index.τ_eq] at h₃
  rw [local_diff h] at h₄
  obtain ⟨hU,he,hz⟩ := hh
  have hp := Row.order (h.datum.v.branches (left_mem_Ico.mpr h.datum.v.pos))
  rw [h₁,h₂] at hp
  rw [h₁,h₂,h₃] at he
  rw [h₁,h₂,h₃,h₄] at hz
  rw [Row.U,h₁,h₂,h₃,h₄] at hU
  exact ⟨hp,he,neg_lt_iff_pos_add.mpr hU,hz⟩

theorem e_lt (h : Control g x) : e g x < 1 := by
  have hp := h.order.1.trans h.order.2
  exact lt_of_mul_lt_mul_right (by rw [one_mul]; exact h.ratio.trans h.order.2) hp.le

theorem margins (h : Control g x) :
    0 < (1-e g x)*(N g x)^2+z g x ∧
    0 < (1+e g x)*z g x+(1-e g x)*((S g x)^2+e g x*(N g x)^2) ∧
    0 < (S g x+N g x)*z g x+(1-e g x)*((S g x)^3+(N g x)^3) := by
  have he : 0 < e g x := Real.exp_pos _
  have hm := sub_pos.mpr (e_lt h)
  have hh := h.order.1
  have hn := hh.trans h.order.2
  have hz : 0 < (1+e g x)*z g x+(1-e g x)*((S g x)^2+e g x*(N g x)^2) := by
    have hu := h.lower
    unfold lowerBound at hu
    rw [div_mul_eq_mul_div,←neg_div] at hu
    have hv := (div_lt_iff₀ (by positivity : 0 < 1+e g x)).mp hu
    linarith only [hv]
  have hd := sub_pos.mpr h.order.2
  have hw := sub_pos.mpr ((mul_lt_of_lt_one_left hh (e_lt h)).trans h.order.2)
  refine ⟨?_,hz,?_⟩
  · apply pos_of_mul_pos_right _ (by positivity : 0 ≤ 1+e g x)
    linarith only [hz,mul_pos hm (mul_pos hd (add_pos hn hh))]
  · apply pos_of_mul_pos_right _ (by positivity : 0 ≤ 1+e g x)
    linarith only [mul_pos hz (add_pos hn hh),mul_pos (mul_pos hm (add_pos hn hh)) (mul_pos hd hw)]

theorem derivatives (h : Control g x) (hr : g.Regular x) (hf : 0 < g.E x) (hg : 0 < g.N x) :
    deriv (X g) x < 0 ∧ deriv (X g*Y g) x < 0 ∧ deriv (X g+Y g) x < 0 := by
  let u := deriv g.E x
  have hu : 0 < u := hr.e
  have he : 0 < e g x := Real.exp_pos _
  have hm := sub_pos.mpr (e_lt h)
  have hs := h.order.1
  have hn := hs.trans h.order.2
  have hd : deriv g.N x = u*e g x := by
    rw [e,Graph.duration,neg_neg,Real.exp_log (div_pos hr.n hr.e)]
    exact (mul_div_cancel₀ _ hr.e.ne').symm
  have hv : deriv g.duration x = u*z g x := (mul_div_cancel₀ _ hr.e.ne').symm
  have hS : HasDerivAt (S g) (-(S g x)^3*u) x := (invderiv hf).comp x hr.E.differentiableAt.hasDerivAt
  have hN : HasDerivAt (N g) (-(N g x)^3*(u*e g x)) x := by
    rw [←hd]
    exact (invderiv hg).comp x hr.N.differentiableAt.hasDerivAt
  have hE : HasDerivAt (e g) (e g x*(-(u*z g x))) x := by
    rw [←hv]
    exact hr.τ.differentiableAt.hasDerivAt.neg.exp
  have hX : HasDerivAt (X g) (-u*e g x*N g x*((1-e g x)*(N g x)^2+z g x)/(1-e g x)^2) x := by
    refine (hN.div (hE.const_sub 1) hm.ne').congr_deriv ?_
    ring
  have hY : HasDerivAt (Y g) (-u*e g x*S g x*((1-e g x)*(S g x)^2+z g x)/(1-e g x)^2) x := by
    refine ((hE.mul hS).div (hE.const_sub 1) hm.ne').congr_deriv ?_
    dsimp only [Pi.mul_apply]
    ring
  have hP : HasDerivAt (X g*Y g) (-u*e g x*N g x*S g x*((1+e g x)*z g x+
      (1-e g x)*((S g x)^2+e g x*(N g x)^2))/(1-e g x)^3) x := by
    refine (hX.mul hY).congr_deriv ?_
    unfold X Y
    field_simp
    ring
  have hQ : HasDerivAt (X g+Y g) (-u*e g x*((S g x+N g x)*z g x+
      (1-e g x)*((S g x)^3+(N g x)^3))/(1-e g x)^2) x := by
    refine (hX.add hY).congr_deriv ?_
    ring
  obtain ⟨h₁,h₂,h₃⟩ := margins h
  rw [hX.deriv,hP.deriv,hQ.deriv]
  simp only [neg_mul,neg_div,neg_lt_zero]
  exact ⟨by positivity,by positivity,by positivity⟩

end Pressure

end

section

open Slide Saddle

namespace Sink
variable {p : Params} (h : Sink p)
include h

theorem controls {b : ℝ} (u : Active (Measure.lower p) b) (hv : read (graph (Measure.lower p)) b < 1)
    (hR : ∀ x y, 0 < x → x < y → y < b → 0 < p.R (p.A-x) → 0 < p.R (p.A-y))
    {x : ℝ} (hx : x ∈ Ico 0 b) :
    Pressure.Control (graph (move (Measure.lower p) x)) (b-x) := by
  have hc : falls (Measure.lower p).b b := by
    rw [←u.datum.force]
    intro x y h₀ h₁ h₂ hd
    exact (left_forcing u ⟨(h₀.trans h₁).le,h₂.le⟩).mpr
      (hR x y h₀ h₁ h₂ ((left_forcing u ⟨h₀.le,(h₁.trans h₂).le⟩).mp hd))
  let v := u.cut hx
  have hi := left_mem_Ico.mpr v.datum.v.pos
  apply Pressure.of_row v
  apply strengthen (v.datum.v.branches hi) (bound_closed v.datum (h.cut_upward u hx) hi)
  rw [active_value]
  exact cut_bound u hc hv hx

/-- From a neutral orbit, any more distant lower turn in the same
restoring well has a physical left excursion. Every truncated section
of that excursion satisfies the strict bounds. -/
theorem physical {Γ : Orbit} {P : ℝ → ℝ} {r : ℝ} (hΓ : Γ ⊆ upperHalfPlane)
    (hr : ReturnAt p.field Γ P r) (hn : deriv P r = 1) :
    ∃ (L : Loop p.field) (d : TwoArcs p L), Set.range L.z = Γ ∧
      read (graph (Measure.lower p)) d.low < 1 ∧
      ∀ b, d.low ≤ b → b < p.A → (∀ x ∈ Icc d.low b, 0 < p.R (p.A-x)) →
      Active (Measure.lower p) b ∧ ∀ x ∈ Ico 0 b,
        Pressure.Control (graph (move (Measure.lower p) x)) (b-x) := by
  obtain ⟨L,he,d,ht⟩ := flights_of_return h.range hΓ hr
  obtain ⟨v,u,h₁,h₂,h₃⟩ := d.paired_shots h.range
  have hlow : p.A-d.low=d.y d.a := by unfold TwoArcs.low TwoArcs.lo; ring
  have hhigh : p.A+d.high=d.y d.b := by unfold TwoArcs.high TwoArcs.hi; ring
  have hm : read (graph (Measure.lower p)) d.low < 1 := by
    have hh : (graph (Measure.upper p)).duration d.high = (graph (Measure.lower p)).duration d.low := by
      rw [hn,d.paired_duration h.range,←h₃,←Real.exp_zero] at ht
      exact sub_eq_zero.mp (Real.exp_injective ht.symm)
    have hi := h.right_value v (by rw [hhigh]; exact d.restoring h.alpha)
    unfold read at hi
    rwa [h₁,h₂,hh] at hi
  refine ⟨L,d,he,hm,fun b hab hb hR => ?_⟩
  have ha (y : ℝ) (hy : y ∈ Icc d.low b) : Active (Measure.lower p) y :=
    h.enlarge u hy.1 (hy.2.trans_lt hb) (fun x hx => hR x ⟨hx.1,hx.2.trans hy.2⟩)
  have hs (x y : ℝ) (hx : 0 < x) (hxy : x < y) (hy : y < b) (hr : 0 < p.R (p.A-x)) :
      0 < p.R (p.A-y) := by
    rcases le_total d.low y with hd|hd
    · exact hR _ ⟨hd,hy.le⟩
    obtain ⟨m,hzero,hms⟩ := L.encloses
    obtain ⟨F⟩ := hor.nonempty_span L (hor_T p)
    obtain ⟨hd₁,hd₂⟩ := restoring_signs L h.range.2.2.2 d.pos F m hms hzero
    have hv : (L.z F.a).2 ≤ p.A-y := by
      have hi := F.lo d.a
      simp only [Perko.Chart.height] at hi
      exact hi.trans (hlow.symm.trans_le (sub_le_sub_left hd _))
    have hw : p.A-x ≤ (L.z F.b).2 := by
      have hi := F.hi d.b
      simp only [Perko.Chart.height] at hi
      exact ((sub_lt_self _ hx).trans d.straddle.2).le.trans hi
    have hi : p.A-x ≤ m.2 := le_of_not_gt (fun hf => hr.not_gt (hd₂ _ ⟨hf,hw⟩))
    exact hd₁ _ ⟨hv,(sub_lt_sub_left hxy _).trans_le hi⟩
  let w := ha b ⟨hab,le_rfl⟩
  exact ⟨w,fun x hx => h.controls w (h.propagate hab ha hm) hs hx⟩

end Sink

namespace Pressure
variable {g : Graph} {t : ℝ} {c : Perko.Chart} {s : Side c}
theorem active_decreases (v : Active s t) (h : Control (graph s) t) :
    deriv (X (graph s)) t < 0 ∧ deriv (X (graph s)*Y (graph s)) t < 0 ∧
    deriv (X (graph s)+Y (graph s)) t < 0 := by
  have hh := v.datum.v.energy_bounds
  rw [v.index.M_eq] at hh
  exact derivatives h v.regular (hh.1.trans hh.2) hh.1

theorem strict_order {a b : ℝ} (hab : a < b) (h : ∀ t ∈ Icc a b, Active s t ∧ Control (graph s) t) :
    X (graph s) b < X (graph s) a ∧
    X (graph s) b*Y (graph s) b < X (graph s) a*Y (graph s) a ∧
    X (graph s) b+Y (graph s) b < X (graph s) a+Y (graph s) a := by
  have hf {f : ℝ → ℝ} (hh : ∀ t ∈ Icc a b, deriv f t < 0) : f b < f a := by
    have hv : StrictAntiOn f (Icc a b) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun t ht => (differentiableAt_of_deriv_ne_zero (hh t ht).ne).continuousAt.continuousWithinAt)
      exact fun _ ht => hh _ (interior_subset ht)
    exact hv ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ hab
  have hd (t : ℝ) (ht : t ∈ Icc a b) := active_decreases (h t ht).1 (h t ht).2
  exact ⟨hf (fun t ht => (hd t ht).1),hf (fun t ht => (hd t ht).2.1),hf (fun t ht => (hd t ht).2.2)⟩

end Pressure

/-- Fixed-ordinate comparison of normalized reciprocal-speed weights
for every pair of more distant physical turns in the same well. -/
theorem ordered {p : Params} (h : Sink p) {Γ : Orbit} {P : ℝ → ℝ} {r : ℝ}
    (hΓ : Γ ⊆ upperHalfPlane) (hr : ReturnAt p.field Γ P r) (hn : deriv P r = 1) :
    ∃ (L : Loop p.field) (d : TwoArcs p L), Set.range L.z = Γ ∧
      ∀ a b, d.low ≤ a → a < b → b < p.A → (∀ x ∈ Icc d.low b, 0 < p.R (p.A-x)) →
      ∀ x ∈ Ico 0 a, let g := graph (move (Measure.lower p) x)
        Pressure.X g (b-x) < Pressure.X g (a-x) ∧
        Pressure.X g (b-x)*Pressure.Y g (b-x) < Pressure.X g (a-x)*Pressure.Y g (a-x) ∧
        Pressure.X g (b-x)+Pressure.Y g (b-x) < Pressure.X g (a-x)+Pressure.Y g (a-x) := by
  obtain ⟨L,d,he,_,hv⟩ := h.physical hΓ hr hn
  refine ⟨L,d,he,fun a b hu hab hb hR x hx => ?_⟩
  apply Pressure.strict_order (sub_lt_sub_right hab x)
  intro t ht
  have hm : a ≤ t+x := by linarith only [ht.1]
  have hp : t+x ≤ b := by linarith only [ht.2]
  obtain ⟨w,hw⟩ := hv (t+x) (hu.trans hm) (hp.trans_lt hb) (fun y hy => hR _ ⟨hy.1,hy.2.trans hp⟩)
  have hi : x ∈ Ico 0 (t+x) := ⟨hx.1,hx.2.trans_le hm⟩
  simpa only [add_sub_cancel_right] using! And.intro (w.cut hi) (hw x hi)

end

end ChamberLeft
