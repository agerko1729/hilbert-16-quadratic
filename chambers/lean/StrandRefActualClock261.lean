/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Local copy of ChamberActualClock.lean from the manuscript archive.
   Only imports have been renamed. -/
import StrandRefHomoclinic261

/-!
The moment equations use the same speed and adjoint as the
parametrized trajectories. Start at the lower turning point.
The discrepancy in the speeds solves a homogeneous linear
equation with coefficient bounded above in outward time. No
integrability of the coefficient at the turn is assumed.
-/

open FourCycles FourCycles.Saddle ChamberPressure ChamberLoopBarrier
open ChamberBranches Set Filter
open scoped Topology
noncomputable section
namespace ChamberActualClock

section

variable {f F : ℝ → ℝ} {b c t : ℝ}

theorem cap (_ht : 0 < t) (hf : ContinuousOn f (Ioc 0 t)) (hc : ∀ᶠ x in 𝓝[>] (0:ℝ), f x ≤ c) :
    ∃ C : ℝ, ∀ x ∈ Ioc 0 t, f x ≤ C := by
  obtain ⟨s,hs,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hc
  rcases le_total t s with he|he
  · exact ⟨c,fun _ hx => h ⟨hx.1,hx.2.trans he⟩⟩
  obtain ⟨y,hy,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr he)
    (hf.mono (fun _ hx => ⟨hs.trans_le hx.1,hx.2⟩))
  refine ⟨max c (f y),fun x hx => ?_⟩
  rcases le_total x s with hk|hk
  · exact (h ⟨hx.1,hk⟩).trans (le_max_left _ _)
  exact (hm ⟨hk,hx.2⟩).trans (le_max_right _ _)

/-- One-sided uniqueness with a possibly unbounded negative coefficient. -/
theorem vanish (ht : 0 < t) (hf : ∀ x ∈ Ioc 0 t, HasDerivAt f (F x*f x) x)
    (hc : ∀ x ∈ Ioc 0 t, F x ≤ c) (hz : Tendsto f (𝓝[>] 0) (𝓝 0)) : f t=0 := by
  let g := fun x => Real.exp (-2*c*x)*f x^2
  have hg (x : ℝ) (hx : x ∈ Ioc 0 t) : HasDerivAt g (2*(F x-c)*g x) x := by
    refine (((hasDerivAt_id' x).const_mul (-2*c)).exp.fun_mul ((hf x hx).fun_pow 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,g]
    ring
  have hm : AntitoneOn g (Ioc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _) (fun _ hx => (hg _ hx).continuousAt.continuousWithinAt)
      (fun _ hx => (hg _ (interior_subset hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    have hd := interior_subset hx
    rw [(hg _ hd).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (sub_nonpos.mpr (hc _ hd))) (by unfold g; positivity)
  have h₀ : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have he : Tendsto (fun x : ℝ => Real.exp (-2*c*x)) (𝓝[>] 0) (𝓝 (Real.exp (-2*c*0))) :=
      (show ContinuousAt (fun x : ℝ => Real.exp (-2*c*x)) 0 by fun_prop).mono_left nhdsWithin_le_nhds
    simpa only [zero_pow (by norm_num : 2≠0),mul_zero] using! he.mul (hz.pow 2)
  have h₁ : g t ≤ 0 := ge_of_tendsto h₀ (by
    filter_upwards [Ioo_mem_nhdsGT ht] with x hx
    exact hm (Ioo_subset_Ioc_self hx) ⟨ht,le_rfl⟩ hx.2.le)
  by_contra hn
  exact h₁.not_gt (mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hn))

theorem constant (ht : 0 < t) (hf : ∀ x ∈ Ioc 0 t, HasDerivAt f 0 x)
    (hz : Tendsto f (𝓝[>] 0) (𝓝 b)) : f t=b := by
  have hg := hz.sub_const b
  rw [sub_self] at hg
  apply sub_eq_zero.mp
  exact vanish (f := fun x => f x-b) (F := fun _ => 0) (c := 0) ht
    (fun x hx => ((hf _ hx).sub_const b).congr_deriv (zero_mul _).symm) (fun _ _ => le_rfl) hg

end

section

variable {p : Params} {j a l u T t H : ℝ} {z : ℝ → Plane}

def speed (p : Params) (x : Plane) := (p.field.eval x).2
def accel (p : Params) (y v : ℝ) := (1+p.q)*v^2/y + p.h y*v+y*p.R y

theorem action (hp : p.saddleRange) {x : Plane} (hy : 0 < x.2) :
    (p.field.eval x).1*x.2+x.1*speed p x = accel p x.2 (speed p x) := by
  have hn := hp.2.2.2
  unfold accel speed
  rw [p.field_eval]
  unfold Params.R Params.xNull Params.h
  dsimp only
  generalize hd : 1+2*p.q=d at hn ⊢
  rw [show p.q=(d-1)/2 by linarith only [hd]]
  field_simp
  ring

theorem trace (hp : p.saddleRange) {x : Plane} (hy : 0 < x.2) :
    p.field.trace x=(1+2*p.q)*speed p x/x.2+p.h x.2 := by
  have hn := hp.2.2.2
  rw [speed,p.field_eval]
  unfold Field.trace Poly.dx Poly.dy Params.h Params.field
  dsimp only
  field_simp [hn]
  ring

theorem motion (hz : p.field.Solution z) (hp : p.saddleRange) (hy : 0 < (z t).2) :
    HasDerivAt (fun x => speed p (z x)) (accel p (z t).2 (speed p (z t))) t := by
  have hx : HasDerivAt (fun t => (z t).1) (p.field.eval (z t)).1 t := (hz t).fst
  have hv : HasDerivAt (fun t => (z t).2) (speed p (z t)) t := (hz t).snd
  rw [←action hp hy]
  apply ((hx.mul hv).add_const (p.A*p.t)).congr_of_eventuallyEq
  exact Eventually.of_forall (fun x => by change speed p (z x)=_; rw [speed,p.field_eval]; rfl)

def Equates (p : Params) (f : Branch) (z : ℝ → Plane) (a t K : ℝ) : Prop :=
  f.X (z t).2 = (p.field.eval (z t)).2 ∧
    r p.q (z t).2 * f.H (z t).2 = K*Real.exp (∫ s in t..a, p.field.trace (z s))

structure Ride (p : Params) (z : ℝ → Plane) (l u a j T : ℝ) : Prop where
  hp : p.saddleRange
  ode : p.field.Solution z
  lo : 0 < l
  start : (z a).2=l
  rest : speed p (z a)=0
  force : 0 < p.R l
  time : 0 < T
  range : ∀ x ∈ Ioc 0 T, (z (a+j*x)).2 ∈ Ioo l u

namespace Ride
variable (h : Ride p z l u a j T)
def when (_ : Ride p z l u a j T) (x : ℝ) := a+j*x
def y (x : ℝ) := (z (h.when x)).2
def v (x : ℝ) := speed p (z (h.when x))
def tr (_ : Ride p z l u a j T) (x : ℝ) := p.field.trace (z x)
def clock (x : ℝ) := ∫ s in a..h.when x, h.tr s

theorem tc (x : ℝ) : HasDerivAt h.when j x := by
  simpa only [mul_one] using! (((hasDerivAt_id' x).const_mul j).const_add a)
theorem yd (x : ℝ) : HasDerivAt h.y (j*h.v x) x := by
  have hv : HasDerivAt (fun s => (z s).2) (h.v x) (h.when x) := (h.ode _).snd
  exact (hv.comp x (h.tc x)).congr_deriv (mul_comm _ _)
theorem vd {x : ℝ} (hy : 0 < h.y x) : HasDerivAt h.v (j*accel p (h.y x) (h.v x)) x :=
  ((motion h.ode h.hp hy).comp x (h.tc x)).congr_deriv (mul_comm _ _)

theorem startY : h.y 0=l := by simp [y,when,h.start]
theorem startV : h.v 0=0 := by simp [v,when,h.rest]

theorem begin : Tendsto h.y (𝓝[>] 0) (𝓝[Ioo l u] l) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · simpa only [h.startY] using ((h.yd 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto h.y (𝓝[>] 0) (𝓝 (h.y 0)))
  filter_upwards [Ioo_mem_nhdsGT h.time] with x hx
  exact h.range _ (Ioo_subset_Ioc_self hx)

theorem tr_cont : Continuous h.tr := by
  have hz : Continuous z := continuous_iff_continuousAt.mpr (fun s => (h.ode s).continuousAt)
  unfold tr Field.trace Poly.dx Poly.dy
  fun_prop

theorem tick (x : ℝ) : HasDerivAt h.clock (j*h.tr (h.when x)) x :=
  ((intervalIntegral.integral_hasDerivAt_right (h.tr_cont.intervalIntegrable a (h.when x))
    h.tr_cont.aestronglyMeasurable.stronglyMeasurableAtFilter h.tr_cont.continuousAt).comp x
    (h.tc x)).congr_deriv (mul_comm _ _)

theorem Rc (y : ℝ) (hy : 0 < y) (hp : p.saddleRange) : ContinuousAt p.R y := by
  have he := mul_ne_zero hp.2.2.2 hy.ne'
  unfold Params.R Params.xNull
  fun_prop (disch := assumption)
end Ride
variable {p : Params} {j a l u T t H : ℝ} {z : ℝ → Plane} {f : Branch}

namespace Ride
variable (h : Ride p z l u a j T)

def free (x : ℝ) := j*(1+p.q)*h.v x/h.y x
def rate (f : Branch) (x : ℝ) := h.free x - h.y x*p.R (h.y x)*(j/f.X (h.y x))
def diff (f : Branch) (x : ℝ) := f.X (h.y x)-h.v x

theorem bound (hf : f.Curve p l u) (hj : ∀ y ∈ Ioo l u, 0 < j*f.X y) :
    ∃ C : ℝ, ∀ x ∈ Ioc 0 T, h.rate f x ≤ C := by
  have hc (x : ℝ) (hy : 0 < h.y x) : ContinuousAt h.free x :=
    (continuousAt_const.mul (h.vd hy).continuousAt).div (h.yd _).continuousAt hy.ne'
  have hR (x : ℝ) (hy : 0 < h.y x) : ContinuousAt (fun y => p.R (h.y y)) x :=
    (Rc _ hy h.hp).comp (h.yd _).continuousAt
  have he : ContinuousOn (h.rate f) (Ioc 0 T) := by
    intro t ht
    have hm := hf.motion (h.y t) (h.range t ht)
    have hy : 0 < h.y t := h.lo.trans (h.range t ht).1
    have hu := (h.yd t).continuousAt
    exact ((hc t hy).sub ((hu.mul (hR t hy)).mul
      (continuousAt_const.div (hm.curve.continuousAt.comp hu) hm.moves))).continuousWithinAt
  have hy : 0 < h.y 0 := h.startY.symm ▸ h.lo
  have h₁ : ∀ᶠ x in 𝓝[>] (0:ℝ), h.free x < h.free 0+1 :=
    ((hc 0 hy).eventually_lt_const (lt_add_one _)).filter_mono nhdsWithin_le_nhds
  have h₂ : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < p.R (h.y x) :=
    ((hR 0 hy).eventually_const_lt (by change 0 < p.R (h.y 0); rw [h.startY]; exact h.force)).filter_mono nhdsWithin_le_nhds
  apply cap (c := h.free 0+1) h.time he
  filter_upwards [Ioo_mem_nhdsGT h.time,h₁,h₂] with x hx hh hk
  have hw : h.y x ∈ Ioo l u := h.range x (Ioo_subset_Ioc_self hx)
  have hv : 0 < j/f.X (h.y x) := div_pos_iff.mpr (mul_pos_iff.mp (hj _ hw))
  exact (sub_le_self _ (mul_pos (mul_pos (h.lo.trans hw.1) hk) hv).le).trans hh.le

theorem homogeneous (hf : f.Curve p l u) {x : ℝ} (hx : x ∈ Ioc 0 T) :
    HasDerivAt (h.diff f) (h.rate f x*h.diff f x) x := by
  have hy : h.y x ∈ Ioo l u := h.range x hx
  have ht := h.lo.trans hy.1
  have hm := hf.motion _ hy
  have hn := hm.moves
  refine (((hm.curve.comp x (h.yd x)).fun_sub (h.vd ht))).congr_deriv ?_
  unfold Branch.speedD accel diff rate free
  field_simp
  ring

theorem exact_speed (hf : f.Curve p l u) (hj : ∀ y ∈ Ioo l u, 0 < j*f.X y)
    (ht : f.Turn l u l H) (hx : t ∈ Ioc 0 T) : f.X (h.y t)=h.v t := by
  obtain ⟨C,hC⟩ := h.bound hf hj
  have hy : 0 < h.y 0 := h.startY.symm ▸ h.lo
  have hv : Tendsto h.v (𝓝[>] 0) (𝓝 0) := by
    simpa only [h.startV] using ((h.vd hy).continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto h.v (𝓝[>] 0) (𝓝 (h.v 0)))
  have he := (ht.speed.comp h.begin).sub hv
  rw [sub_self] at he
  exact sub_eq_zero.mp (vanish (f := h.diff f) (F := h.rate f) hx.1
    (fun x hu => h.homogeneous hf ⟨hu.1,hu.2.trans hx.2⟩)
    (fun x hu => hC _ ⟨hu.1,hu.2.trans hx.2⟩) he)
end Ride

variable {p : Params} {j a l u T t H q y : ℝ} {z : ℝ → Plane} {f : Branch}

private theorem dr (hy : 0 < y) :
    HasDerivAt (ChamberLoopBarrier.r q) (-(1+2*q)*ChamberLoopBarrier.r q y/y) y := by
  have hh := (Real.hasDerivAt_rpow_const (p := -(2*q)) (Or.inl hy.ne')).div
    (hasDerivAt_id' y) hy.ne'
  refine hh.congr_deriv ?_
  rw [Real.rpow_sub_one hy.ne']
  unfold ChamberLoopBarrier.r; field_simp; ring

namespace Ride
variable (h : Ride p z l u a j T)

def sealed (f : Branch) (x : ℝ) := ChamberLoopBarrier.r p.q (h.y x)*f.H (h.y x)*Real.exp (h.clock x)

theorem zero (hf : f.Curve p l u) (hj : ∀ y ∈ Ioo l u, 0 < j*f.X y)
    (ht : f.Turn l u l H) (hx : t ∈ Ioc 0 T) :
    HasDerivAt (h.sealed f) 0 t := by
  have hy : h.y t ∈ Ioo l u := h.range t hx
  have hu := h.lo.trans hy.1
  have hv := h.exact_speed hf hj ht hx
  have hm := hf.motion _ hy
  have hp := hm.moves
  have hd := ((dr (q := p.q) hu).fun_mul hm.adjoint).comp t (h.yd t)
  refine (hd.fun_mul (h.tick t).exp).congr_deriv ?_
  have he : h.tr (h.when t)=(1+2*p.q)*h.v t/h.y t+p.h (h.y t) := trace h.hp hu
  simp only [Function.comp_apply,Branch.weightD,he,←hv]
  field_simp
  ring

theorem initial (ht : f.Turn l u l H) :
    Tendsto (h.sealed f) (𝓝[>] 0) (𝓝 (ChamberLoopBarrier.r p.q l*H)) := by
  have h₁ := (dr (q := p.q) h.lo).continuousAt.tendsto.comp
    (h.begin.mono_right nhdsWithin_le_nhds)
  have h₂ := ht.common.comp h.begin
  have h₃ := (h.tick 0).exp.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have he : h.clock 0=0 := by simp [clock,when]
  simpa only [he,Real.exp_zero,mul_one] using! (h₁.mul h₂).mul h₃

include h in
theorem read (hf : f.Curve p l u) (hj : ∀ y ∈ Ioo l u, 0 < j*f.X y)
    (ht : f.Turn l u l H) :
    Equates p f z a (a+j*T) (ChamberLoopBarrier.r p.q l*H) := by
  have hh := constant h.time (fun t hx => h.zero hf hj ht hx) (h.initial ht)
  refine ⟨h.exact_speed hf hj ht (right_mem_Ioc.mpr h.time),?_⟩
  have he : (∫ s in (a+j*T)..a, p.field.trace (z s))= -h.clock T := intervalIntegral.integral_symm _ _
  rw [he,Real.exp_neg,←div_eq_mul_inv,eq_div_iff (Real.exp_ne_zero _)]
  exact hh

end Ride

theorem pos {K : ℝ} (he : Equates p f z a t K) (hy : 0 < (z t).2) (hf : 0 < f.H (z t).2) : 0 < K :=
  pos_of_mul_pos_left (he.2 ▸ mul_pos (rpos hy) hf) (Real.exp_pos _).le

variable {p : Params} {a l u b t H : ℝ} {z : ℝ → Plane} {w : ℝ → ℝ} {Γ : Orbit}
  {c : ChamberRight.Homoclinic p} {P : ℝ → ℝ} {r₀ : ℝ}

theorem rise (B : Bundle p w l u b) (hf : B.f.Turn l u l H) (hp : p.saddleRange)
    (hz : p.field.Solution z) (hs : (z a).2=l) (hr : speed p (z a)=0)
    (hR : 0 < p.R l) (ht : a < t) (he : ∀ y ∈ Ioc a t, (z y).2 ∈ Ioo l u) :
    Equates p B.f z a t (r p.q l*H) := by
  have ride : Ride p z l u a 1 (t-a) := ⟨hp,hz,B.lo,hs,hr,hR,sub_pos.mpr ht,
    fun s h => he (a+1*s) ⟨by linarith only [h.1],by linarith only [h.2]⟩⟩
  have hd := ride.read B.rise (fun y hy => mul_pos zero_lt_one (B.signs _ hy).1) hf
  rwa [show a+1*(t-a)=t by ring] at hd

theorem fall (B : Bundle p w l u b) (hf : B.g.Turn l u l H) (hp : p.saddleRange)
    (hz : p.field.Solution z) (hs : (z a).2=l) (hr : speed p (z a)=0)
    (hR : 0 < p.R l) (ht : t < a) (he : ∀ y ∈ Ico t a, (z y).2 ∈ Ioo l u) :
    Equates p B.g z a t (r p.q l*H) := by
  have ride : Ride p z l u a (-1) (a-t) := ⟨hp,hz,B.lo,hs,hr,hR,sub_pos.mpr ht,
    fun s h => he (a+(-1)*s) ⟨by linarith only [h.2],by linarith only [h.1]⟩⟩
  have hd := ride.read B.fall (fun y hy => mul_pos_of_neg_of_neg (by norm_num) (B.signs _ hy).2.1) hf
  rwa [show a+(-1)*(a-t)=t by ring] at hd

theorem periodic (d : ChamberLoopGeometry.Data Γ c)
    (B : Bundle p w (p.A-d.d.low) (p.A+d.d.high) b) :
    ∃ K > (0:ℝ), (∀ t ∈ Ioo d.d.a d.d.b, Equates p B.f d.L.z d.d.a t K) ∧
      (∀ t ∈ Ioo d.d.b d.d.c, Equates p B.g d.L.z d.d.c t K) := by
  let v := d.d
  have hl : p.A-v.low=v.lo := by unfold TwoArcs.low; ring
  have hu : p.A+v.high=v.hi := by unfold TwoArcs.high; ring
  have hR : 0 < p.R (p.A-v.low) := by rw [hl]; exact v.bottom
  have hr (x : ℝ) (hx : x ∈ Ioo v.a v.b) : (d.L.z x).2 ∈ Ioo (p.A-v.low) (p.A+v.high) := by
    rw [hl,hu]
    exact ⟨v.rising_mono (left_mem_Icc.mpr v.ab.le) (Ioo_subset_Icc_self hx) hx.1,
      v.rising_mono (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr v.ab.le) hx.2⟩
  have hf (x : ℝ) (hx : x ∈ Ioo v.b v.c) : (d.L.z x).2 ∈ Ioo (p.A-v.low) (p.A+v.high) := by
    rw [hl,hu,←v.cy]
    exact ⟨v.falling_anti (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr v.bc.le) hx.2,
      v.falling_anti (left_mem_Icc.mpr v.bc.le) (Ioo_subset_Icc_self hx) hx.1⟩
  obtain ⟨H,hh,hh'⟩ := B.start
  let K := r p.q (p.A-v.low)*H
  have h₁ (t : ℝ) (ht : t ∈ Ioo v.a v.b) : Equates p B.f d.L.z v.a t K :=
    rise B hh d.hp d.L.ode hl.symm v.turn_a hR ht.1 (fun _ hx => hr _ ⟨hx.1,hx.2.trans_lt ht.2⟩)
  have h₂ (t : ℝ) (ht : t ∈ Ioo v.b v.c) : Equates p B.g d.L.z v.c t K :=
    fall B hh' d.hp d.L.ode (v.cy.trans hl.symm) (by rw [v.closed]; exact v.turn_a) hR ht.2
      (fun _ hx => hf _ ⟨ht.1.trans_le hx.1,hx.2⟩)
  obtain ⟨x,hx,hx'⟩ := exists_between v.ab
  exact ⟨K,pos (h₁ _ ⟨hx,hx'⟩) (v.pos x) (B.signs _ (hr _ ⟨hx,hx'⟩)).2.2.1,h₁,h₂⟩

end

variable {p : Params} {a l u b t H : ℝ} {z : ℝ → Plane} {w : ℝ → ℝ} {Γ : Orbit}
  {c : ChamberRight.Homoclinic p} {P : ℝ → ℝ} {r₀ : ℝ}


theorem period_trace (d : ChamberLoopGeometry.Data Γ c) (hr : ReturnAt p.field Γ P r₀) (hn : deriv P r₀=1) :
    (∫ t in d.d.a..d.d.c, p.field.trace (d.L.z t))=0 := by
  have hΓ : Γ ⊆ upperHalfPlane := by
    rw [←d.same]
    rintro _ ⟨y,rfl⟩
    exact d.d.pos y
  obtain ⟨L,he,v,ht⟩ := flights_of_return d.hp hΓ hr
  rw [hn,v.paired_duration d.hp,←(v.paired_shots d.hp).2.2.2.2,←Real.exp_zero] at ht
  obtain ⟨h₁,h₂⟩ := ChamberBranches.heights v d.d (he.trans d.same.symm)
  rw [h₁,h₂,(d.d.paired_shots d.hp).2.2.2.2] at ht
  exact Real.exp_injective ht.symm

theorem neutral (d : ChamberLoopGeometry.Data Γ c) (hr : ReturnAt p.field Γ P r₀) (hn : deriv P r₀=1)
    (B : Bundle p w (p.A-d.d.low) (p.A+d.d.high) b) :
    ∃ K > (0:ℝ), (∀ t ∈ Ioo d.d.a d.d.b, Equates p B.f d.L.z d.d.a t K) ∧
      (∀ t ∈ Ioo d.d.b d.d.c, Equates p B.g d.L.z d.d.a t K) := by
  obtain ⟨K,hK,hf,hg⟩ := periodic d B
  refine ⟨K,hK,hf,fun t ht => ?_⟩
  have hc : Continuous (fun t => p.field.trace (d.L.z t)) := d.d.trace_cont
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hc.intervalIntegrable t d.d.a) (hc.intervalIntegrable d.d.a d.d.c)
  rw [period_trace d hr hn,add_zero] at h
  unfold Equates
  rw [h]
  exact hg t ht

theorem projected (c : ChamberRight.Homoclinic p) {j : ℝ} (hj : j^2=1) (ht : 0 < t) :
    (c.z (j*t)).2 ∈ Ioo (p.A-c.M) (p.A+c.h) := by
  let Y := fun x => (c.z (j*x)).2
  have hd (x : ℝ) : HasDerivAt Y (j*(p.field.eval (c.z (j*x))).2) x := by
    have hy : HasDerivAt (fun s => (c.z s).2) _ (j*x) := (c.ode (j*x)).snd
    refine (hy.comp x ((hasDerivAt_id' x).const_mul j)).congr_deriv ?_
    ring
  have hm : StrictMonoOn Y (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (fun t _ => (hd t).continuousAt.continuousWithinAt)
    rw [interior_Ici]
    exact fun t h => (hd t).deriv.symm ▸ c.advance j t hj h
  have he : Tendsto Y atTop (𝓝 (p.A+c.h)) := (continuous_snd.tendsto _).comp (c.stop j hj)
  have h₁ : Y 0=p.A-c.M := by unfold Y; rw [mul_zero,c.turn]
  have h₂ : Y (t+1) ≤ p.A+c.h := ge_of_tendsto he (by
    filter_upwards [eventually_ge_atTop (t+1)] with x hx
    exact hm.monotoneOn (by linarith : 0 ≤ t+1) (by linarith : 0 ≤ x) hx)
  exact ⟨h₁ ▸ hm (mem_Ici.mpr le_rfl) ht.le ht,(hm ht.le (by linarith : 0 ≤ t+1) (lt_add_one _)).trans_le h₂⟩

theorem infinite_solo (hs : p.saddleRange) (B : Bundle p w (p.A-c.M) (p.A+c.h) b) :
    ∃ K > (0:ℝ), (∀ t, 0 < t → Equates p B.f c.z 0 t K) ∧ (∀ t, t < 0 → Equates p B.g c.z 0 t K) := by
  have hl : (c.z 0).2=p.A-c.M := by rw [c.turn]
  have hv : speed p (c.z 0)=0 := by rw [speed,c.turn,p.field_nullcline B.lo.ne']
  have hR := ChamberLoopGeometry.bottom c
  have hr (t : ℝ) (ht : 0 < t) : (c.z t).2 ∈ Ioo (p.A-c.M) (p.A+c.h) := by
    simpa only [one_mul] using projected c (j := 1) (by norm_num) ht
  have hf (t : ℝ) (ht : t < 0) : (c.z t).2 ∈ Ioo (p.A-c.M) (p.A+c.h) := by
    simpa only [neg_one_mul,neg_neg] using projected c (j := -1) (by norm_num) (neg_pos.mpr ht)
  obtain ⟨H,hh,hh'⟩ := B.start
  let K := r p.q (p.A-c.M)*H
  have h₁ (t : ℝ) (ht : 0 < t) : Equates p B.f c.z 0 t K :=
    rise B hh hs c.ode hl hv hR ht (fun _ hx => hr _ hx.1)
  have h₂ (t : ℝ) (ht : t < 0) : Equates p B.g c.z 0 t K :=
    fall B hh' hs c.ode hl hv hR ht (fun _ hx => hf _ hx.2)
  have hy := hr 1 zero_lt_one
  exact ⟨K,pos (h₁ 1 zero_lt_one) (B.lo.trans hy.1) (B.signs _ hy).2.2.1,h₁,h₂⟩

theorem infinite (d : ChamberLoopGeometry.Data Γ c) (B : Bundle p w (p.A-c.M) (p.A+c.h) b) :
    ∃ K > (0:ℝ), (∀ t, 0 < t → Equates p B.f c.z 0 t K) ∧ (∀ t, t < 0 → Equates p B.g c.z 0 t K) :=
  infinite_solo d.hp B

end ChamberActualClock
