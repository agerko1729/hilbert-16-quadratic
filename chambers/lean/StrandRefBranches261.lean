/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Local copy of ChamberBranches.lean from the manuscript archive.
   Only imports have been renamed. -/
import StrandRefLoopGeometry261
import StrandRefPressureIntegral261
import StrandRefAscentRows261
import StrandRefAscentBridge261

/-!
Construct the signed adjoints from a neutral return and a monotone
homoclinic trajectory. Match the section data, control both branches
at the saddle and derive the normalized pressure comparison at a
negative double root. The comparison concerns the explicit rows
and affine expressions in Normalize.Complete.

The time truncation and derivative gluing arguments adapt
FourCycles.SlideCut and FourCycles.Motion from agerko1729/hilbert-16-quadratic,
commit 6d37592575d94f88fe62dfdfc4c5bff25506a7fd.
-/

open Set Filter FourCycles ChamberRight ChamberLoopGeometry ChamberPressure
open scoped Topology ContDiff
noncomputable section
namespace ChamberBranches

open Response Slide Saddle

section

section
open ChamberLoopGeometry.Terminal
variable {c : Perko.Chart} {s : Side c} {k h : ℝ}

theorem velocity (v : sideShot s k h) {x : ℝ} (hx : x ∈ Ico 0 h) :
    Slide.velocity (move s x) k (h-x)=s.v (v.z (Terminal.time v x)) := by
  have hm := Ico_subset_Icc_self hx
  have hp := hx.1.trans_lt hx.2
  have hi := inside v hm
  have ht : 0 < Terminal.time v x := hi.1.lt_of_ne (by
    intro hn
    have he := reading v hm
    rw [←hn,zero] at he
    exact he.symm.not_lt hx.2)
  have hy : (v.z (Terminal.time v x)).2 = s.y x :=
    (s.yx _).symm.trans (congrArg s.y (reading v hm))
  let q : Shot (oriented c.field k) (turning s h) (s.y x) := {
    z := v.z, d := Terminal.time v x,pos := ht,ode := fun t hu => v.ode _ ⟨hu.1,hu.2.trans hi.2⟩,
    start := v.start, endrow := hy,
    forward := by
      intro t hu
      have he : s.y x-s.y h=(h-x)/h*(s.m-s.y h) := by unfold Side.y; field_simp; ring
      change 0 < (s.y x-s.y h)*_
      rw [he,mul_assoc]
      exact mul_pos (div_pos (sub_pos.mpr hx.2) hp) (v.forward _ ⟨hu.1,hu.2.trans hi.2⟩) }
  unfold Slide.velocity landing foot outlet
  rw [move_turn]
  rw [show (move s x).m=s.y x from rfl,q.terminal]
  unfold Side.v
  rw [hy]
  rfl

theorem velocity_end (v : sideShot s k h) (w : Returning s h) :
    Tendsto (fun x => Slide.velocity (move s x) k (h-x)) (𝓝[<] h) (𝓝 0) := by
  have ht : Tendsto (Terminal.time v) (𝓝[<] h) (𝓝 0) := by
    have hm := tc v w.pos h (right_mem_Icc.mpr w.pos.le)
    rw [ContinuousWithinAt,stop v w.pos] at hm
    exact hm.mono_left (nhdsWithin_le_of_mem (Filter.mem_of_superset (Ioo_mem_nhdsLT w.pos) Ioo_subset_Icc_self))
  have hv := (v.ode 0 (left_mem_Icc.mpr v.pos.le)).continuousAt
  have hw : 0 < (v.z 0).2 := by rw [v.start]; exact w.high
  have he := ((s.smooth_v hw).continuousAt.comp hv).tendsto.comp ht
  have hz : s.v (v.z 0)=0 := by rw [v.start]; simp [Side.v,Slide.turn,neg_div]
  change Tendsto _ _ (𝓝 (s.v (v.z 0))) at he
  rw [hz] at he
  apply he.congr'
  filter_upwards [Ioo_mem_nhdsLT w.pos] with x hx
  exact (velocity v (Ioo_subset_Ico_self hx)).symm
end

namespace Low
variable {c : Perko.Chart} (s : Side c) (h : ℝ)
def n (x : ℝ) := Slide.speed ((graph (move s x)).N (h-x))
def d (x : ℝ) := Slide.speed ((graph (move s x)).E (h-x))
def W (x : ℝ) := Real.exp (Interior.J s h x-Interior.J s h 0)/(1-Interior.e s h 0)
def U (x : ℝ) := Interior.e s h x*W s h x

theorem diff (x : ℝ) : W s h x-U s h x=Interior.G s h x := by unfold U W Interior.G; ring

variable {s h} (v : Active s h)
include v

theorem pos (hx : x ∈ Ico 0 h) :
    0 < n s h x ∧ 0 < d s h x ∧ 0 < W s h x ∧ 0 < U s h x := by
  let w := v.cut hx
  obtain ⟨hp,hn⟩ := w.shots.some.signs w.toReturning w.unit
  obtain ⟨h₁,h₂⟩ := w.shots.some.speeds w.toReturning w.unit
  have hw : 0 < W s h x := div_pos (Real.exp_pos _) (Interior.margin v (left_mem_Ico.mpr v.pos))
  exact ⟨by rw [n,h₂]; exact neg_pos.mpr hn,by rwa [d,h₁],hw,mul_pos (Real.exp_pos _) hw⟩

theorem speed (hx : x ∈ Ico 0 h) :
    HasDerivAt (n s h) (s.b x / n s h x + s.a x) x ∧
    HasDerivAt (d s h) (s.b x / d s h x - s.a x) x := by
  let w := v.cut hx
  obtain ⟨hd,hn,_⟩ := w.shots.some.moving w.toReturning w.unit
  change HasDerivAt (n (move s x) (h-x)) _ _ at hn
  change HasDerivAt (d (move s x) (h-x)) _ _ at hd
  rw [moved_a,moved_b,zero_add] at hn hd
  let q := fun y => y-x
  have hq : HasDerivAt q 1 x := (hasDerivAt_id' x).sub_const x
  have hz : 0=q x := (sub_self _).symm
  rw [hz] at hn hd
  have hf : n (move s x) (h-x) ∘ q = n s h := by
    funext y
    simp only [n,Function.comp_apply,q,move_move,show x+(y-x)=y by ring,show h-x-(y-x)=h-y by ring]
  have hg : d (move s x) (h-x) ∘ q = d s h := by
    funext y
    simp only [d,Function.comp_apply,q,move_move,show x+(y-x)=y by ring,show h-x-(y-x)=h-y by ring]
  constructor
  · simpa only [mul_one,hf] using! hn.comp x hq
  simpa only [mul_one,hg] using! hd.comp x hq

theorem weight (hx : x ∈ Ico 0 h) :
    HasDerivAt (W s h) (-s.a x * W s h x / n s h x) x ∧
    HasDerivAt (U s h) (s.a x * U s h x / d s h x) x := by
  obtain ⟨he,hj⟩ := Interior.moving v hx
  have h₁ : Interior.n s h x=1/n s h x := rfl
  have h₂ : Interior.v s h x=1/d s h x := rfl
  have hw : HasDerivAt (W s h) (-s.a x * W s h x / n s h x) x := by
    refine ((hj.sub_const (Interior.J s h 0)).exp.div_const (1-Interior.e s h 0)).congr_deriv ?_
    rw [W,h₁]
    ring
  refine ⟨hw,(he.fun_mul hw).congr_deriv ?_⟩
  rw [U,h₁,h₂]
  ring

theorem stop : Tendsto (n s h) (𝓝[<] h) (𝓝 0) ∧ Tendsto (d s h) (𝓝[<] h) (𝓝 0) := by
  let f := v.shots.some
  have hn := (velocity_end f.ret v.toReturning).neg
  rw [neg_zero] at hn
  constructor
  · apply hn.congr'
    filter_upwards [Ioo_mem_nhdsLT v.pos] with x hx
    let w := v.cut (Ioo_subset_Ico_self hx)
    exact (w.shots.some.speeds w.toReturning w.unit).2.symm
  apply (velocity_end f.launch v.toReturning).congr'
  filter_upwards [Ioo_mem_nhdsLT v.pos] with x hx
  let w := v.cut (Ioo_subset_Ico_self hx)
  exact (w.shots.some.speeds w.toReturning w.unit).1.symm

theorem common : ∃ a, Tendsto (W s h) (𝓝[<] h) (𝓝 a) ∧ Tendsto (U s h) (𝓝[<] h) (𝓝 a) := by
  let f := v.shots.some
  let E := fun x => Real.exp (Terminal.sample f.ret x - Terminal.sample f.launch x)
  let J := fun x => - Terminal.sample f.ret x + (1+2*c.q)*Real.log (s.y x)
  have he : ContinuousOn E (Icc 0 h) :=
    ((Terminal.sample_cont f.ret v.pos).sub (Terminal.sample_cont f.launch v.pos)).rexp
  have hr : ContinuousOn s.y (Icc 0 h) := fun t _ => (row_deriv s t).continuousAt.continuousWithinAt
  have hj : ContinuousOn J (Icc 0 h) :=
    (Terminal.sample_cont f.ret v.pos).neg.add (continuousOn_const.mul (hr.log (fun x hx => (v.toReturning.rows x hx).ne')))
  have hm : 𝓝[<] h ≤ 𝓝[Icc 0 h] h :=
    nhdsWithin_le_of_mem (Filter.mem_of_superset (Ioo_mem_nhdsLT v.pos) Ioo_subset_Icc_self)
  have h₁ : Tendsto (Interior.J s h) (𝓝[<] h) (𝓝 (J h)) := by
    apply ((hj h (right_mem_Icc.mpr v.pos.le)).mono_left hm).congr'
    filter_upwards [Ioo_mem_nhdsLT v.pos] with x hx
    rw [Interior.J,Terminal.divergence f.ret (Ioo_subset_Ico_self hx)]
  have h₂ : Tendsto (Interior.e s h) (𝓝[<] h) (𝓝 1) := by
    have hz : E h=1 := by simp [E,Terminal.sample_zero f.ret v.pos,Terminal.sample_zero f.launch v.pos]
    rw [←hz]
    apply ((he h (right_mem_Icc.mpr v.pos.le)).mono_left hm).congr'
    filter_upwards [Ioo_mem_nhdsLT v.pos] with x hx
    let hk := Ioo_subset_Ico_self hx
    let w := v.cut hk
    have ht := w.shots.some.divergence w.toReturning
    rw [show (move s x).e=s.e from rfl,Terminal.divergence f.launch hk,Terminal.divergence f.ret hk] at ht
    unfold Interior.e ChamberLeft.Pressure.e
    rw [ht,neg_sub]
  let a := Real.exp (J h-Interior.J s h 0)/(1-Interior.e s h 0)
  have hw : Tendsto (W s h) (𝓝[<] h) (𝓝 a) := ((h₁.sub_const _).rexp).div_const _
  exact ⟨a,hw,by simpa only [one_mul] using! h₂.mul hw⟩
end Low

end

section

variable {p : Params} {h m k j x y σ : ℝ}

def stretch (p : Params) (y : ℝ) := y^2 / S p y
def push (p : Params) (y : ℝ) := (S p y)^2 * p.R y / y^3

theorem positive (p : Params) (hy : 0 < y) : 0 < stretch p y :=
  div_pos (sq_pos_of_pos hy) (S_pos p hy)

theorem stretch_d (p : Params) (hy : 0 < y) :
    HasDerivAt (stretch p) ((1+p.q)*stretch p y/y) y := by
  have hz := (S_pos p hy).ne'
  refine (((hasDerivAt_id' y).fun_pow 2).fun_div (S_deriv p hy) hz).congr_deriv ?_
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  unfold stretch Sd Params.k
  field_simp
  ring

/-- A monotone leg in mechanical coordinates, at displacement x
from the section in direction k. The sign of the vertical speed is j. -/
structure Strip (p : Params) (h k j : ℝ) where
  v : ℝ → ℝ
  w : ℝ → ℝ
  vc : ContinuousOn v (Ico 0 h)
  wc : ContinuousOn w (Ico 0 h)
  pos : ∀ x ∈ Ico 0 h, 0 < v x ∧ 0 < w x
  vd : ∀ x ∈ Ioo 0 h, HasDerivAt v
    (k*(j*heightD p (p.A+k*x) + push p (p.A+k*x)/v x)) x
  wd : ∀ x ∈ Ioo 0 h, HasDerivAt w
    (-k*j*heightD p (p.A+k*x)*w x/v x) x
  stop : Tendsto v (𝓝[<] h) (𝓝 0)

theorem lower_law (hp : p.saddleRange) (hy : 0 < p.A-x) :
    (Measure.lower p).a x = -heightD p (p.A-x) ∧
    (Measure.lower p).b x = -push p (p.A-x) := by
  have hx : (Measure.lower p).y x=p.A-x := by change p.A+(-1)*x=_; ring
  rw [Side.a,Side.b,hx,Measure.weight (s := Measure.lower p) rfl hy,Perko.Chart.back_damping,
    chart_damping p hy hp.2.2.2,Perko.Chart.back_force,chart_R,show (Measure.lower p).e= -1 from rfl]
  unfold heightD Params.h push
  constructor <;> field_simp

theorem bottom (u : Active (Measure.lower p) m) : 0 < p.A-m := by
  have h := u.high
  change 0 < p.A+(-1)*m at h
  linarith

def rising (hp : p.saddleRange) (u : Active (Measure.lower p) m) : Strip p m (-1) 1 where
  v := Low.n _ m
  w := Low.W _ m
  vc x hx := (Low.speed u hx).1.continuousAt.continuousWithinAt
  wc x hx := (Low.weight u hx).1.continuousAt.continuousWithinAt
  pos x hx := ⟨(Low.pos u hx).1,(Low.pos u hx).2.2.1⟩
  vd x hx := by
    refine (Low.speed u (Ioo_subset_Ico_self hx)).1.congr_deriv ?_
    obtain ⟨ha,hb⟩ := lower_law hp (x := x) (by linarith only [bottom u,hx.2])
    rw [ha,hb,show p.A+(-1)*x=p.A-x by ring]; ring
  wd x hx := by
    refine (Low.weight u (Ioo_subset_Ico_self hx)).1.congr_deriv ?_
    rw [(lower_law hp (x := x) (by linarith only [bottom u,hx.2])).1,show p.A+(-1)*x=p.A-x by ring]; ring
  stop := (Low.stop u).1

def falling (hp : p.saddleRange) (u : Active (Measure.lower p) m) : Strip p m (-1) (-1) where
  v := Low.d _ m
  w := Low.U _ m
  vc x hx := (Low.speed u hx).2.continuousAt.continuousWithinAt
  wc x hx := (Low.weight u hx).2.continuousAt.continuousWithinAt
  pos x hx := ⟨(Low.pos u hx).2.1,(Low.pos u hx).2.2.2⟩
  vd x hx := by
    refine (Low.speed u (Ioo_subset_Ico_self hx)).2.congr_deriv ?_
    obtain ⟨ha,hb⟩ := lower_law hp (x := x) (by linarith only [bottom u,hx.2])
    rw [ha,hb,show p.A+(-1)*x=p.A-x by ring]; ring
  wd x hx := by
    refine (Low.weight u (Ioo_subset_Ico_self hx)).2.congr_deriv ?_
    rw [(lower_law hp (x := x) (by linarith only [bottom u,hx.2])).1,show p.A+(-1)*x=p.A-x by ring]; ring
  stop := (Low.stop u).2


theorem upper_law (hA : 0 < p.A) (hx : 0 < x) :
    -ChamberRight.drag p x*ChamberRight.force p x=push p (p.A+x) := by
  have hy := add_pos hA hx
  have hn : p.A+x-p.A ≠ 0 := by linarith
  unfold push ChamberRight.drag ChamberRight.force heightD Saddle.W
  field_simp

def upper (hA : 0 < p.A) (hh : 0 < h) (w : Leg (ChamberRight.drag p) (ChamberRight.force p) h j) : Strip p h 1 j where
  v := w.v
  w := w.w
  vc := w.cont.mono Ico_subset_Icc_self
  wc := w.wc
  pos x hx := ⟨w.positive _ hx,w.wp _ hx⟩
  vd x hx := by
    refine (w.vd x hx).congr_deriv ?_
    simp only [one_mul,←upper_law hA hx.1]
    unfold ChamberRight.drag; ring
  wd x hx := by simpa only [one_mul,neg_one_mul,ChamberRight.drag] using w.wd x hx
  stop := by
    have hv := w.cont h (right_mem_Icc.mpr hh.le)
    rw [ContinuousWithinAt,w.stop] at hv
    exact hv.mono_left (nhdsWithin_le_of_mem (Filter.mem_of_superset (Ioo_mem_nhdsLT hh) Ioo_subset_Icc_self))

namespace Strip
variable (w : Strip p h k j) (σ : ℝ)

def chart : Branch where
  X y := j*stretch p y*w.v (k*(y-p.A))
  H y := σ*w.w (k*(y-p.A))

theorem chart_motion (hj : j=1 ∨ j= -1) (hk : k=1 ∨ k= -1)
    (hy : 0 < y) (hx : k*(y-p.A) ∈ Ioo 0 h) :
    (w.chart σ).Motion p y := by
  have hh : p.A+k*(k*(y-p.A))=y := by rcases hk with rfl|rfl <;> ring
  let q := fun y => k*(y-p.A)
  have hd : HasDerivAt q k y := by simpa only [mul_one] using ((hasDerivAt_id' y).sub_const p.A).const_mul k
  have hv := (w.vd _ hx).comp y hd
  have hw := (w.wd _ hx).comp y hd
  rw [hh] at hv hw
  have hhj : j ≠ 0 := by rcases hj with rfl|rfl <;> norm_num
  have hn := (w.pos _ (Ioo_subset_Ico_self hx)).1.ne'
  have hs := (S_pos p hy).ne'
  refine ⟨mul_ne_zero (mul_ne_zero hhj (positive p hy).ne') hn,
    (((stretch_d p hy).const_mul j).fun_mul hv).congr_deriv ?_,(hw.const_mul σ).congr_deriv ?_⟩
  · simp only [Branch.speedD,chart,Function.comp_apply,q]
    unfold heightD push stretch Params.h
    field_simp
    rcases hk with rfl|rfl <;> rcases hj with rfl|rfl <;> ring
  simp only [Branch.weightD,chart]
  unfold heightD stretch Params.h
  field_simp
  rcases hk with rfl|rfl <;> rcases hj with rfl|rfl <;> ring
end Strip

end

section

variable {p : Params} {h m j x y A σ : ℝ}

def patch (A m h : ℝ) (f g : ℝ → ℝ) := ChamberLoopGeometry.join A (clip f m) (clip g h)

namespace Patch
variable {f g : ℝ → ℝ}

theorem lower (hl : A-m < y) (hu : y ≤ A) :
    patch A m h f g y = f (A-y) := by rw [patch,ChamberLoopGeometry.join,ite_eq_left hu,clip_pos (by linarith : A-y < m)]

theorem higher (hl : A < y) (hu : y < A+h) :
    patch A m h f g y = g (y-A) := by rw [patch,ChamberLoopGeometry.join,ite_eq_right hl.not_ge,clip_pos (by linarith : y-A < h)]

theorem outside (hm : 0 < m) (hh : 0 < h) (hy : y ∉ Ioo (A-m) (A+h)) :
    patch A m h f g y=0 := by
  unfold patch ChamberLoopGeometry.join
  split
  · apply clip_end
    by_contra! hn
    exact hy ⟨by linarith,by linarith⟩
  · apply clip_end
    by_contra! hn
    exact hy ⟨by linarith,by linarith⟩

theorem pos (hf : ∀ z ∈ Ico 0 m, 0 < f z) (hg : ∀ z ∈ Ico 0 h, 0 < g z)
    (hy : y ∈ Ioo (A-m) (A+h)) : 0 < patch A m h f g y := by
  rcases le_or_gt y A with hl|hr
  · rw [lower hy.1 hl]; exact hf _ ⟨sub_nonneg.mpr hl,by linarith only [hy.1]⟩
  rw [higher hr hy.2]; exact hg _ ⟨(sub_pos.mpr hr).le,by linarith only [hy.2]⟩

theorem cont (hm : 0 < m) (hh : 0 < h) (he : f 0=g 0)
    (hf : ContinuousOn f (Ico 0 m)) (hg : ContinuousOn g (Ico 0 h)) :
    ContinuousAt (patch A m h f g) A := by
  have ha : A-m/2 < A := by linarith
  have hb : A < A+h/2 := by linarith
  have hl : ContinuousOn (patch A m h f g) (Icc (A-m/2) A) := by
    have hu : MapsTo (fun x : ℝ => A-x) (Icc (A-m/2) A) (Ico 0 m) :=
      fun _ hx => ⟨by linarith only [hx.2],by linarith only [hx.1,hm]⟩
    apply (hf.comp (by fun_prop) hu).congr
    exact fun _ hx => lower (by linarith only [hx.1,hm]) hx.2
  have hr : ContinuousOn (patch A m h f g) (Icc A (A+h/2)) := by
    have hu : MapsTo (fun x : ℝ => x-A) (Icc A (A+h/2)) (Ico 0 h) :=
      fun _ hx => ⟨by linarith only [hx.1],by linarith only [hx.2,hh]⟩
    apply (hg.comp (by fun_prop) hu).congr
    intro x hx
    rcases hx.1.lt_or_eq with ht|rfl
    · exact higher ht (by linarith only [hx.2,hh])
    simp only [lower (sub_lt_self _ hm) le_rfl,Function.comp_apply,sub_self,he]
  have hu := hl.union_of_isClosed hr isClosed_Icc isClosed_Icc
  rw [Icc_union_Icc_eq_Icc ha.le hb.le] at hu
  exact hu.continuousAt (Icc_mem_nhds ha hb)

theorem bot_map : Tendsto (fun y => A-y) (𝓝[Ioo (A-m) (A+h)] (A-m)) (𝓝[<] m) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa only [sub_sub_cancel] using! ((tendsto_id.const_sub A).mono_left nhdsWithin_le_nhds :
      Tendsto _ (𝓝[Ioo (A-m) (A+h)] (A-m)) (𝓝 (A-(A-m))))
  filter_upwards [self_mem_nhdsWithin] with y hy
  change A-y < m
  linarith only [hy.1]

theorem top_map : Tendsto (fun y => y-A) (𝓝[Ioo (A-m) (A+h)] (A+h)) (𝓝[<] h) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa only [add_sub_cancel_left] using! ((tendsto_id.sub_const A).mono_left nhdsWithin_le_nhds :
      Tendsto _ (𝓝[Ioo (A-m) (A+h)] (A+h)) (𝓝 (A+h-A)))
  filter_upwards [self_mem_nhdsWithin] with y hy
  change y-A < h
  linarith only [hy.2]

theorem bot_limit (hm : 0 < m) (ht : Tendsto f (𝓝[<] m) (𝓝 x)) :
    Tendsto (patch A m h f g) (𝓝[Ioo (A-m) (A+h)] (A-m)) (𝓝 x) := by
  apply (ht.comp bot_map).congr'
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (sub_lt_self A hm)).filter_mono nhdsWithin_le_nhds] with y hy hu
  exact (lower hy.1 hu.le).symm

theorem top_limit (hh : 0 < h) (ht : Tendsto g (𝓝[<] h) (𝓝 x)) :
    Tendsto (patch A m h f g) (𝓝[Ioo (A-m) (A+h)] (A+h)) (𝓝 x) := by
  apply (ht.comp top_map).congr'
  filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds (lt_add_of_pos_right A hh)).filter_mono nhdsWithin_le_nhds] with y hy hu
  exact (higher hu hy.2).symm
end Patch
private theorem extend_join {a c b : ℝ} {f g : ℝ → ℝ} (ha : a < c) (hb : c < b)
    (hf : ContinuousAt f c) (hg : ContinuousAt g c)
    (hd : ∀ t ∈ Ioo a b, t ≠ c → HasDerivAt f (g t) t) :
    ∀ t ∈ Ioo a b, HasDerivAt f (g t) t := by
  intro t ht
  rcases eq_or_ne t c with he | he
  swap
  · exact hd t ht he
  subst t
  have hl (x : ℝ) (hx : x ∈ Ioo a c) := hd x ⟨hx.1, hx.2.trans hb⟩ hx.2.ne
  have hr (x : ℝ) (hx : x ∈ Ioo c b) := hd x ⟨ha.trans hx.1, hx.2⟩ hx.1.ne'
  have A : HasDerivWithinAt f (g c) (Iic c) c := by
    apply hasDerivWithinAt_Iic_of_tendsto_deriv
      (fun x hx => (hl x hx).differentiableAt.differentiableWithinAt)
      hf.continuousWithinAt (Ioo_mem_nhdsLT ha)
    apply (hg.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [Ioo_mem_nhdsLT ha] with x hx
    exact (hl x hx).deriv.symm
  have B : HasDerivWithinAt f (g c) (Ici c) c := by
    apply hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun x hx => (hr x hx).differentiableAt.differentiableWithinAt)
      hf.continuousWithinAt (Ioo_mem_nhdsGT hb)
    apply (hg.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [Ioo_mem_nhdsGT hb] with x hx
    exact (hr x hx).deriv.symm
  simpa using A.union B

variable {p : Params} {h m j x y A σ : ℝ}

structure Blend (p : Params) (m h j : ℝ) where
  left : Strip p m (-1) j
  right : Strip p h 1 j
  lo : 0 < p.A-m
  mp : 0 < m
  hp : 0 < h
  dir : j=1 ∨ j= -1
  range : p.saddleRange
  speed : left.v 0 = right.v 0
  weight : left.w 0 = right.w 0

theorem transport {f g : Branch} (hf : f.Motion p y)
    (hx : g.X =ᶠ[𝓝 y] f.X) (hh : g.H =ᶠ[𝓝 y] f.H) : g.Motion p y := by
  have he := hx.eq_of_nhds
  have hu := hh.eq_of_nhds
  refine ⟨he.trans_ne hf.moves,(hf.curve.congr_of_eventuallyEq hx).congr_deriv ?_,
    (hf.adjoint.congr_of_eventuallyEq hh).congr_deriv ?_⟩
  · rw [Branch.speedD,Branch.speedD,he]
  rw [Branch.weightD,Branch.weightD,he,hu]

namespace Blend
variable (w : Blend p m h j) (σ : ℝ)

def b : Branch where
  X y := j*stretch p y*patch p.A m h w.left.v w.right.v y
  H y := σ*patch p.A m h w.left.w w.right.w y

theorem pos (hy : y ∈ Ioo (p.A-m) (p.A+h)) :
    0 < j*(w.b σ).X y ∧ (0 < σ → 0 < (w.b σ).H y) := by
  have hv := Patch.pos (fun x hx => (w.left.pos x hx).1) (fun x hx => (w.right.pos x hx).1) hy
  have hw := Patch.pos (fun x hx => (w.left.pos x hx).2) (fun x hx => (w.right.pos x hx).2) hy
  refine ⟨?_,fun hσ => mul_pos hσ hw⟩
  have hj : 0 < j*j := by rcases w.dir with rfl|rfl <;> norm_num
  change 0 < j*(j*stretch p y*_)
  rw [←mul_assoc,←mul_assoc]
  exact mul_pos (mul_pos hj (positive p (w.lo.trans hy.1))) hv

theorem across (hy : y ∈ Ioo (p.A-m) (p.A+h)) (hn : y ≠ p.A) :
    (w.b σ).Motion p y := by
  rcases hn.lt_or_gt with hl|hr
  · have hu : (-1)*(y-p.A) ∈ Ioo 0 m := ⟨by linarith,by linarith only [hy.1]⟩
    apply transport (w.left.chart_motion σ w.dir (Or.inr rfl) (w.lo.trans hy.1) hu)
    all_goals
      filter_upwards [Ioo_mem_nhds hy.1 hl] with z hz
      simp only [b,Strip.chart,Patch.lower hz.1 hz.2.le,neg_one_mul,neg_sub]
  have hu : 1*(y-p.A) ∈ Ioo 0 h := ⟨by linarith,by linarith only [hy.2]⟩
  apply transport (w.right.chart_motion σ w.dir (Or.inl rfl) (w.lo.trans hy.1) hu)
  all_goals
    filter_upwards [Ioo_mem_nhds hr hy.2] with z hz
    simp only [b,Strip.chart,Patch.higher hz.1 hz.2,one_mul]

theorem curve : (w.b σ).Curve p (p.A-m) (p.A+h) := by
  let f := w.b σ
  have ha := sub_lt_self p.A w.mp
  have hb := lt_add_of_pos_right p.A w.hp
  have hn (y : ℝ) (hy : y ∈ Ioo (p.A-m) (p.A+h)) : f.X y ≠ 0 :=
    right_ne_zero_of_mul (w.pos σ hy).1.ne'
  have hs : ContinuousAt f.X p.A :=
    (continuousAt_const.mul (stretch_d p w.range.1).continuousAt).mul
      (Patch.cont w.mp w.hp w.speed w.left.vc w.right.vc)
  have ht : ContinuousAt f.H p.A :=
    continuousAt_const.mul (Patch.cont w.mp w.hp w.weight w.left.wc w.right.wc)
  have h₁ := w.range.1.ne'
  have h₂ := hn p.A ⟨ha,hb⟩
  have h₃ := mul_ne_zero w.range.2.2.2 h₁
  have hc : ContinuousAt (f.speedD p) p.A := by
    unfold Branch.speedD Params.h Params.R Params.xNull
    fun_prop (disch := assumption)
  have hd : ContinuousAt (f.weightD p) p.A := by
    unfold Branch.weightD Params.h
    fun_prop (disch := assumption)
  refine ⟨?_,?_⟩
  · exact fun y hy => ⟨hn y hy,
      extend_join ha hb hs hc (fun _ ht hh => (w.across σ ht hh).curve) y hy,
      extend_join ha hb ht hd (fun _ ht hh => (w.across σ ht hh).adjoint) y hy⟩
  intro y hy
  simp only [b,Patch.outside w.mp w.hp hy,mul_zero]

theorem bot (hw : Tendsto w.left.w (𝓝[<] m) (𝓝 x)) :
    (w.b σ).Turn (p.A-m) (p.A+h) (p.A-m) (σ*x) := by
  have hs := ((stretch_d p w.lo).continuousAt.const_mul j).continuousWithinAt (s := Ioo (p.A-m) (p.A+h))
  have hv := Patch.bot_limit (g := w.right.v) (A := p.A) (h := h) w.mp w.left.stop
  exact ⟨by simpa only [mul_zero] using! hs.tendsto.mul hv,(Patch.bot_limit w.mp hw).const_mul σ⟩

theorem top_speed : Tendsto (w.b σ).X (𝓝[Ioo (p.A-m) (p.A+h)] (p.A+h)) (𝓝 0) := by
  have hs := ((stretch_d p (add_pos w.range.1 w.hp)).continuousAt.const_mul j).continuousWithinAt
    (s := Ioo (p.A-m) (p.A+h))
  have hv := Patch.top_limit (f := w.left.v) (A := p.A) (m := m) w.hp w.right.stop
  simpa only [mul_zero] using! hs.tendsto.mul hv

theorem top (hw : Tendsto w.right.w (𝓝[<] h) (𝓝 x)) :
    (w.b σ).Turn (p.A-m) (p.A+h) (p.A+h) (σ*x) :=
  ⟨w.top_speed σ,(Patch.top_limit w.hp hw).const_mul σ⟩
end Blend

end

section

variable {p : Params} {a W : ℝ → ℝ} {h m j x y d D b σ : ℝ}

/-- At a simple saddle the mechanical force vanishes with derivative
strictly negative. Encode its two-sided derivative estimates locally. -/
structure Wall (a W : ℝ → ℝ) (h : ℝ) where
  b : ℝ
  near : b ∈ Ioo 0 h
  c : ℝ
  C : ℝ
  cp : 0 < c
  small : c ≤ 1
  large : 1 < C
  drag : ∀ x ∈ Ioo b h, 0 < a x
  stop : W h = 0
  cont : ContinuousOn W (Icc b h)
  rate : ∀ x ∈ Ioo b h, ∃ t : ℝ, 2*c < t ∧ t < C-1 ∧ HasDerivAt W (-a x*t) x

namespace Wall
variable (w : Wall a W h) (r : Leg a W h j) (hj : j=1 ∨ j= -1)
include w r hj

theorem sandwich (hx : x ∈ Ioo w.b h) :
    w.c*r.v x < W x ∧ W x < w.C*r.v x := by
  have hl : -1 ≤ j := by rcases hj with rfl|rfl <;> norm_num
  have hr : j ≤ 1 := by rcases hj with rfl|rfl <;> norm_num
  have hv := r.cont.mono (Icc_subset_Icc_left w.near.1.le)
  constructor
  · have he := Excursion.positive_before (f := fun z => W z-w.c*r.v z)
      (w.cont.sub (continuousOn_const.mul hv)) (by simp only [w.stop,r.stop,mul_zero,sub_zero,le_refl])
    apply sub_pos.mp (he ?_ x hx)
    intro z hz hf
    have hu : z ∈ Ioo 0 h := ⟨w.near.1.trans hz.1,hz.2⟩
    obtain ⟨t,ht,_,hd⟩ := w.rate z hz
    have hg := r.positive z (Ioo_subset_Ico_self hu)
    have hk : W z / r.v z ≤ w.c := (div_le_iff₀ hg).mpr (sub_nonpos.mp hf)
    have ho : -2 ≤ j-W z/r.v z := by linarith only [hl,hk,w.small]
    have hn : -t-w.c*(j-W z/r.v z) < 0 := by
      linarith only [ht,mul_le_mul_of_nonneg_left ho w.cp.le]
    rw [(hd.fun_sub ((r.vd z hu).const_mul w.c)).deriv]
    linarith only [mul_neg_of_pos_of_neg (w.drag z hz) hn]
  have he := Excursion.positive_before (f := fun z => w.C*r.v z-W z)
    ((continuousOn_const.mul hv).sub w.cont) (by simp only [w.stop,r.stop,mul_zero,sub_zero,le_refl])
  apply sub_pos.mp (he ?_ x hx)
  intro z hz hf
  have hu : z ∈ Ioo 0 h := ⟨w.near.1.trans hz.1,hz.2⟩
  obtain ⟨t,_,ht,hd⟩ := w.rate z hz
  have hg := r.positive z (Ioo_subset_Ico_self hu)
  have hk : w.C ≤ W z / r.v z := (le_div_iff₀ hg).mpr (sub_nonpos.mp hf)
  have ho : j-W z/r.v z ≤ 1-w.C := by linarith only [hr,hk]
  have hn : w.C*(j-W z/r.v z)+t < 0 := by
    linarith only [ht,mul_le_mul_of_nonneg_left ho (zero_lt_one.trans w.large).le,sq_nonneg (w.C-1)]
  rw [(((r.vd z hu).const_mul w.C).fun_sub hd).deriv]
  linarith only [mul_neg_of_pos_of_neg (w.drag z hz) hn]

/-- The potentially growing adjoint times a fractional power of
mechanical speed stays bounded. -/
theorem attenuate :
    AntitoneOn (fun z => r.w z*(r.v z)^(1/(1+w.c))) (Ioo w.b h) := by
  let k := 1/(1+w.c)
  have hp : 0 < 1+w.c := add_pos zero_lt_one w.cp
  have hk : 0 < k := one_div_pos.mpr hp
  have he : k*(1+w.c)=1 := div_mul_cancel₀ 1 hp.ne'
  have hj' : -1 ≤ j := by rcases hj with rfl|rfl <;> norm_num
  let f := fun z => r.w z*(r.v z)^k
  have hm (z : ℝ) (hz : z ∈ Ioo w.b h) : HasDerivAt f
      (a z*r.w z*(r.v z)^k/r.v z * (k*(j-W z/r.v z)-j)) z := by
    have hu : z ∈ Ioo 0 h := ⟨w.near.1.trans hz.1,hz.2⟩
    have hv := r.positive z (Ioo_subset_Ico_self hu)
    refine ((r.wd z hu).fun_mul ((r.vd z hu).rpow_const (p := k) (Or.inl hv.ne'))).congr_deriv ?_
    rw [Real.rpow_sub hv,Real.rpow_one]
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _) (fun t ht => (hm t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hm t (interior_subset ht)).differentiableAt.differentiableWithinAt)
  intro z hz
  have ht := interior_subset hz
  have hu : z ∈ Ico 0 h := ⟨(w.near.1.trans ht.1).le,ht.2⟩
  have hv := r.positive z hu
  have hw := r.wp z hu
  have ha := w.drag z ht
  have hb : w.c ≤ W z/r.v z := (le_div_iff₀ hv).mpr (w.sandwich r hj ht).1.le
  have hf : k ≤ 1 := by linarith only [he,mul_pos hk w.cp]
  rw [(hm z ht).deriv]
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  linarith only [he,mul_le_mul_of_nonneg_left hb hk.le,
    mul_le_mul_of_nonneg_left hj' (sub_nonneg.mpr hf)]

theorem velocity : Tendsto (fun x => r.v x*r.w x) (𝓝[<] h) (𝓝 0) := by
  let k := 1/(1+w.c)
  have hk : 0 < 1-k := sub_pos.mpr ((div_lt_one (add_pos zero_lt_one w.cp)).mpr (lt_add_of_pos_right _ w.cp))
  obtain ⟨z,hz,ht⟩ := exists_between w.near.2
  have hh := w.near.1.trans w.near.2
  have hc := r.cont h (right_mem_Icc.mpr hh.le)
  rw [ContinuousWithinAt,r.stop] at hc
  have hd : Tendsto r.v (𝓝[<] h) (𝓝 0) := hc.mono_left
    (nhdsWithin_le_of_mem (Filter.mem_of_superset (Ioo_mem_nhdsLT hh) Ioo_subset_Icc_self))
  have he := (hd.rpow_const (p := 1-k) (Or.inr hk.le)).const_mul (r.w z*(r.v z)^k)
  rw [Real.zero_rpow hk.ne',mul_zero] at he
  refine squeeze_zero' ?_ ?_ he
  · filter_upwards [Ioo_mem_nhdsLT hh] with x hx
    exact (mul_pos (r.positive x (Ioo_subset_Ico_self hx)) (r.wp x (Ioo_subset_Ico_self hx))).le
  filter_upwards [Ioo_mem_nhdsLT ht] with x hx
  have hu := r.positive x ⟨(w.near.1.trans (hz.trans hx.1)).le,hx.2⟩
  have hq : r.w x*(r.v x)^k ≤ r.w z*(r.v z)^k :=
    w.attenuate r hj ⟨hz,ht⟩ ⟨hz.trans hx.1,hx.2⟩ hx.1.le
  have hl := mul_le_mul_of_nonneg_right hq (Real.rpow_nonneg hu.le (1-k))
  rw [mul_assoc,←Real.rpow_add hu,show k+(1-k)=1 by ring,Real.rpow_one,mul_comm (r.w x)] at hl
  exact hl

theorem force : Tendsto (fun x => W x*r.w x) (𝓝[<] h) (𝓝 0) := by
  have hv := (w.velocity r hj).const_mul w.C
  rw [mul_zero] at hv
  refine squeeze_zero' ?_ ?_ hv
  · filter_upwards [Ioo_mem_nhdsLT w.near.2] with x hx
    have ht : x ∈ Ico 0 h := ⟨(w.near.1.trans hx.1).le,hx.2⟩
    exact (mul_pos ((mul_pos w.cp (r.positive _ ht)).trans (w.sandwich r hj hx).1) (r.wp _ ht)).le
  filter_upwards [Ioo_mem_nhdsLT w.near.2] with x hx
  have ht : x ∈ Ico 0 h := ⟨(w.near.1.trans hx.1).le,hx.2⟩
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (w.sandwich r hj hx).2.le (r.wp _ ht).le
end Wall

theorem slope_cont (hA : 0 < p.A) (hy : p.A < y) : ContinuousAt (slope p) y := by
  have hp := hA.trans hy
  have hs := (S_deriv p hp).continuousAt
  have ha := (heightD_right p hp hy).ne'
  have hn := sub_pos.mpr hy
  have hc : ContinuousAt (heightD p) y := by unfold heightD; fun_prop (disch := positivity)
  unfold Saddle.slope regularD Jd Sd poleD
  fun_prop (disch := first | assumption | positivity)

theorem wall (hp : p.saddleRange) (hq : p.q ≠ -1) (hh : 0 < h)
    (hr : p.R (p.A+h)=0) (hs : slope p (p.A+h)<0) :
    Nonempty (Wall (ChamberRight.drag p) (ChamberRight.force p) h) := by
  let t := fun x => -slope p (p.A+x)
  have ht : 0 < t h := neg_pos.mpr hs
  let c := min 1 (t h/4)
  let C := t h+2
  have hc : 0 < c := lt_min zero_lt_one (by linarith)
  have ha : 2*c < t h := by linarith only [ht,min_le_right 1 (t h/4)]
  have hb : t h < C-1 := by unfold C; linarith
  have hf : ContinuousAt t h :=
    ((slope_cont hp.1 (lt_add_of_pos_right _ hh)).comp (continuousAt_const.add (continuousAt_id' h))).neg
  have hl : ∀ᶠ x in 𝓝[<] h, 2*c < t x ∧ t x < C-1 :=
    ((hf.eventually_const_lt ha).and (hf.eventually_lt_const hb)).filter_mono nhdsWithin_le_nhds
  obtain ⟨v,hv,hv'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hl
  obtain ⟨b,hb',ht'⟩ := exists_between (max_lt hh hv)
  have hu := (le_max_left 0 v).trans_lt hb'
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt (ChamberRight.force p) (-ChamberRight.drag p x*t x) x := by
    refine ((W_deriv_all p hp hq (add_pos hp.1 hx) (lt_add_of_pos_right p.A hx).ne').comp x
      ((hasDerivAt_id' x).const_add p.A)).congr_deriv ?_
    unfold ChamberRight.drag t; ring
  refine ⟨⟨b,⟨hu,ht'⟩,c,C,hc,min_le_left _ _,by unfold C; linarith,?_,?_,?_,?_⟩⟩
  · intro x hx
    exact heightD_right p (add_pos hp.1 (hu.trans hx.1)) (lt_add_of_pos_right _ (hu.trans hx.1))
  · simp only [ChamberRight.force,Saddle.W,hr,mul_zero,zero_div]
  · exact fun x hx => (hd x (hu.trans_le hx.1)).continuousAt.continuousWithinAt
  intro x hx
  obtain ⟨h₁,h₂⟩ := hv' ⟨((le_max_right 0 v).trans_lt hb').trans hx.1,hx.2⟩
  exact ⟨t x,h₁,h₂,hd x (hu.trans hx.1)⟩

end

section

variable {p : Params} {j m h σ y : ℝ}

def cover (p : Params) (y : ℝ) := (y-p.A)*(1+y)/S p y

theorem cover_c (hp : 0 < y) : ContinuousAt (cover p) y := by
  have h₁ := (S_pos p hp).ne'
  have h₂ := (S_deriv p hp).continuousAt
  unfold cover
  fun_prop (disch := assumption)

theorem cover_p (hp : 0 < p.A) (hy : p.A < y) : 0 < cover p y :=
  div_pos (mul_pos (sub_pos.mpr hy) (add_pos zero_lt_one (hp.trans hy))) (S_pos p (hp.trans hy))

theorem uncover (hp : 0 < p.A) (hy : p.A < y) :
    p.R y= -cover p y*ChamberRight.force p (y-p.A) := by
  have ht := hp.trans hy
  have hh := (sub_pos.mpr hy).ne'
  have hs := (S_pos p ht).ne'
  rw [ChamberRight.force,show p.A+(y-p.A)=y by ring]
  unfold cover Saddle.W
  field_simp

namespace Blend
variable (w : Blend p m h j)
  (W : Wall (ChamberRight.drag p) (ChamberRight.force p) h)
  (r : Leg (ChamberRight.drag p) (ChamberRight.force p) h j)
  (he : w.right = upper w.range.1 w.hp r)
include W r he

theorem saddle (σ : ℝ) : (w.b σ).Saddle p (p.A-m) (p.A+h) (p.A+h) := by
  let K := 𝓝[Ioo (p.A-m) (p.A+h)] (p.A+h)
  have hp := add_pos w.range.1 w.hp
  have hy : ∀ᶠ y in K, p.A < y ∧ y < p.A+h := by
    filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds (lt_add_of_pos_right p.A w.hp)).filter_mono nhdsWithin_le_nhds] with y hy hu
    exact ⟨hu,hy.2⟩
  have hw : Tendsto (fun y : ℝ => y-p.A) K (𝓝[<] h) := Patch.top_map
  refine ⟨w.top_speed σ,?_,?_⟩
  · have hz := (W.velocity r w.dir).comp hw
    have hc : Tendsto (stretch p) K _ := (stretch_d p hp).continuousAt.mono_left nhdsWithin_le_nhds
    have ht := ((hc.const_mul (j*σ)).mul hz)
    rw [mul_zero] at ht
    apply ht.congr'
    filter_upwards [hy] with y hy
    simp only [Function.comp_apply,b,Patch.higher hy.1 hy.2,he,upper]
    ring
  have hz := (W.force r w.dir).comp hw
  have hc : Tendsto (cover p) K _ := (cover_c hp).mono_left nhdsWithin_le_nhds
  have ht := ((hc.const_mul (-σ)).mul hz)
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [hy] with y hy
  rw [uncover w.range.1 hy.1]
  simp only [Function.comp_apply,b,Patch.higher hy.1 hy.2,he,upper]
  ring

theorem guard (hσ : 0 < σ) :
    ∃ j' c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝[Ioo (p.A-m) (p.A+h)] (p.A+h),
      c ≤ j'*(p.R y/(w.b σ).X y) ∧ 0 ≤ (w.b σ).H y := by
  let K := 𝓝[Ioo (p.A-m) (p.A+h)] (p.A+h)
  let d := fun y => cover p y / stretch p y
  have hp := add_pos w.range.1 w.hp
  have hd : 0 < d (p.A+h) := div_pos (cover_p w.range.1 (lt_add_of_pos_right _ w.hp)) (positive p hp)
  have hc : ContinuousAt d (p.A+h) :=
    (cover_c hp).div (stretch_d p hp).continuousAt (positive p hp).ne'
  have hy : ∀ᶠ y in K, d (p.A+h)/2 < d y := (hc.eventually_const_lt (half_lt_self hd)).filter_mono nhdsWithin_le_nhds
  have hx : ∀ᶠ y in K, y-p.A ∈ Ioo W.b h := Patch.top_map.eventually (Ioo_mem_nhdsLT W.near.2)
  refine ⟨-j,d (p.A+h)/2*W.c,mul_pos (half_pos hd) W.cp,?_⟩
  filter_upwards [hy,hx,self_mem_nhdsWithin] with y hy hx hm
  have ht := W.near.1.trans hx.1
  have hv := r.positive (y-p.A) ⟨ht.le,hx.2⟩
  have hu := (le_div_iff₀ hv).mpr (W.sandwich r w.dir hx).1.le
  refine ⟨?_,((w.pos σ hm).2 hσ).le⟩
  have hr : -j*(p.R y/(w.b σ).X y)=d y*(ChamberRight.force p (y-p.A)/r.v (y-p.A)) := by
    have hj : j ≠ 0 := by rcases w.dir with rfl|rfl <;> norm_num
    have hs := (positive p (w.lo.trans hm.1)).ne'
    rw [uncover w.range.1 (sub_pos.mp ht)]
    simp only [b,Patch.higher (sub_pos.mp ht) hm.2,he,upper,d]
    field_simp
  rw [hr]
  exact mul_le_mul hy.le hu W.cp.le ((half_pos hd).trans hy).le
end Blend

end

section

variable {p : Params} {m h σ x : ℝ} {Γ : Orbit} {c : Homoclinic p} {P : ℝ → ℝ} {r : ℝ}

theorem bounds {L : Loop p.field} (d : TwoArcs p L) {z : Plane} (hz : z ∈ Set.range L.z) :
    z.2 ∈ Icc d.lo d.hi := by
  rw [←d.periodic.image_Icc (sub_pos.mpr (d.ab.trans d.bc)) d.a,show d.a+(d.c-d.a)=d.c by ring] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  rcases le_total t d.b with hu|hu
  · exact ⟨d.rising_mono.monotoneOn ⟨le_rfl,d.ab.le⟩ ⟨ht.1,hu⟩ ht.1,
      d.rising_mono.monotoneOn ⟨ht.1,hu⟩ ⟨d.ab.le,le_rfl⟩ hu⟩
  rw [←d.cy]
  exact ⟨d.falling_anti.antitoneOn ⟨hu,ht.2⟩ ⟨d.bc.le,le_rfl⟩ ht.2,
    d.falling_anti.antitoneOn ⟨le_rfl,d.bc.le⟩ ⟨hu,ht.2⟩ hu⟩

theorem heights {L M : Loop p.field} (d : TwoArcs p L) (e : TwoArcs p M)
    (hh : Set.range L.z=Set.range M.z) : d.low=e.low ∧ d.high=e.high := by
  have h₁ : e.lo ≤ d.lo := (bounds e (hh ▸ mem_range_self d.a)).1
  have h₂ : d.lo ≤ e.lo := (bounds d (hh.symm ▸ mem_range_self e.a)).1
  have h₃ : d.hi ≤ e.hi := (bounds e (hh ▸ mem_range_self d.b)).2
  have h₄ : e.hi ≤ d.hi := (bounds d (hh.symm ▸ mem_range_self e.b)).2
  simp only [TwoArcs.low,TwoArcs.high,le_antisymm h₂ h₁,le_antisymm h₃ h₄,and_self]

abbrev Fits {p : Params} (m : ℝ) {h : ℝ} (i : ChamberRight.Pair (ChamberRight.drag p) (ChamberRight.force p) h) :=
  Start i ((ChamberRight.lower p).E m) ((ChamberRight.lower p).N m) (ChamberLeft.Pressure.e (ChamberRight.lower p) m)

theorem inner_fits (u : ChamberLoopGeometry.Data Γ c) (hr : ReturnAt p.field Γ P r) (hn : deriv P r=1) :
    Fits u.d.low u.i := by
  have hΓ : Γ ⊆ upperHalfPlane := by
    rw [←u.same]
    rintro _ ⟨t,rfl⟩
    exact u.d.pos t
  obtain ⟨L,he,d,ht⟩ := flights_of_return u.hp hΓ hr
  obtain ⟨_,_,h₁,h₂,h₃⟩ := d.paired_shots u.hp
  have hh : (graph (Measure.upper p)).duration d.high = (graph (Measure.lower p)).duration d.low := by
    rw [hn,d.paired_duration u.hp,←h₃,←Real.exp_zero] at ht
    exact sub_eq_zero.mp (Real.exp_injective ht.symm)
  obtain ⟨h₄,h₅⟩ := heights d u.d (he.trans u.same.symm)
  rw [h₄,h₅] at h₁ h₂ hh
  have ha := Regular.initial u.upper.datum u.hp
  unfold Regular.e at ha
  rw [u.upper.index.τ_eq,u.upper.index.M_eq,hh,h₂] at ha
  unfold Fits
  rw [show (ChamberRight.lower p).E u.d.low = (graph (Measure.upper p)).E u.d.high from h₁.symm]
  exact ha

theorem outer_fits (u : ChamberLoopGeometry.Data Γ c) : Fits c.M u.o :=
  Ray.initial _ _ u.hp u.he (c.energy 1 (by norm_num) u.hp) (c.energy (-1) (by norm_num) u.hp)

theorem regular_end {M τ : ℝ → ℝ} {E : ℝ} (d : (Measure.upper p).Data M τ E h) (hp : p.saddleRange) :
    ∃ a, Tendsto (Regular.pair d hp).n.w (𝓝[<] h) (𝓝 a) ∧ Tendsto (Regular.pair d hp).s.w (𝓝[<] h) (𝓝 a) := by
  have hc : ContinuousOn (fun x => Regular.C τ E / d.v.R x) (Icc 0 h) := by
    rw [show Icc 0 h = Icc 0 d.v.h by rw [d.height]]
    exact continuousOn_const.div d.v.continuous_R (fun _ hx => (d.v.labels hx).2.ne')
  have hd : ContinuousOn (fun x => Regular.C τ E / d.v.U x) (Icc 0 h) := by
    rw [show Icc 0 h = Icc 0 d.v.h by rw [d.height]]
    exact continuousOn_const.div d.v.continuous_U (fun _ hx => (d.v.labels hx).1.ne')
  have hh : 0 < h := d.height ▸ d.v.pos
  have he : d.v.R h=d.v.U h := by
    have hh : d.v.R d.v.h=d.v.U d.v.h := by rw [Traversal.R,Traversal.U,d.v.turn]
    rwa [d.height] at hh
  have hm : 𝓝[<] h ≤ 𝓝[Icc 0 h] h :=
    nhdsWithin_le_of_mem (Filter.mem_of_superset (Ioo_mem_nhdsLT hh) Ioo_subset_Icc_self)
  refine ⟨Regular.C τ E / d.v.R h,?_,?_⟩
  · apply ((hc h (right_mem_Icc.mpr hh.le)).mono_left hm).congr'
    filter_upwards [Ioo_mem_nhdsLT hh] with x hx
    have ht : x ∈ Ico 0 d.v.h := by rw [d.height]; exact Ioo_subset_Ico_self hx
    change _ = Regular.C τ E / D d.v.g (E,x)
    rw [(d.v.right ht).2]
  rw [he]
  apply ((hd h (right_mem_Icc.mpr hh.le)).mono_left hm).congr'
  filter_upwards [Ioo_mem_nhdsLT hh] with x hx
  have ht : x ∈ Ico 0 d.v.h := by rw [d.height]; exact Ioo_subset_Ico_self hx
  change _ = Regular.C τ E / D d.v.f (E,x)
  rw [(d.v.left ht).2]

end

section

variable {p : Params} {m h σ x b l t : ℝ} {Γ : Orbit} {c : Homoclinic p} {P : ℝ → ℝ} {r : ℝ}

structure Bundle (p : Params) (w : ℝ → ℝ) (l t b : ℝ) where
  f : Branch
  g : Branch
  same : ChamberPressure.E f g = w
  lo : 0 < l
  sectionL : l < p.A
  sectionU : p.A < t
  top : t ≤ b
  rise : f.Curve p l t
  fall : g.Curve p l t
  signs : ∀ y ∈ Ioo l t, 0 < f.X y ∧ g.X y < 0 ∧ 0 < f.H y ∧ 0 < g.H y
  start : ∃ h, f.Turn l t l h ∧ g.Turn l t l h
  stop : (∃ h, f.Turn l t t h ∧ g.Turn l t t h) ∨
    (t=b ∧ f.Saddle p l t t ∧ g.Saddle p l t t ∧ f.Guard p l t ∧ g.Guard p l t)

theorem Bundle.integral {w : ℝ → ℝ} (v : Bundle p w l t b)
    (hp : ChamberCollision.Basic p) (hq : p.q < 1/2) :
    ∃ M m d S, ChamberAscent.Row p.q p.A w M m d S ∧
      ChamberAscent.Identity p.q p.A p.α p.β p.θ M m d S := by
  rw [←v.same]
  exact integrals hp hq v.lo v.sectionL v.sectionU v.rise v.fall v.start (v.stop.imp_right And.right)

namespace Fits
variable {i : ChamberRight.Pair (ChamberRight.drag p) (ChamberRight.force p) h}
    (v : Fits m i) (hp : p.saddleRange) (hh : 0 < h) (u : Active (Measure.lower p) m)

def rise : Blend p m h 1 where
  left := rising hp u
  right := upper hp.1 hh i.n
  lo := bottom u
  mp := u.pos
  hp := hh
  dir := Or.inl rfl
  range := hp
  speed := by
    simp only [rising,upper,Low.n,sub_zero,move_zero]
    exact v.n.symm
  weight := by
    simp only [rising,upper,Low.W,sub_self,Real.exp_zero,Interior.e,sub_zero,move_zero]
    exact v.up.symm

def fall : Blend p m h (-1) where
  left := falling hp u
  right := upper hp.1 hh i.s
  lo := bottom u
  mp := u.pos
  hp := hh
  dir := Or.inr rfl
  range := hp
  speed := by
    simp only [falling,upper,Low.d,sub_zero,move_zero]
    exact v.s.symm
  weight := by
    simp only [falling,upper,Low.U,Low.W,sub_self,Real.exp_zero,Interior.e,sub_zero,move_zero]
    rw [v.down]
    unfold ChamberRight.lower; ring

def signed (m σ : ℝ) (i : ChamberRight.Pair (ChamberRight.drag p) (ChamberRight.force p) h) (y : ℝ) :=
  σ*patch p.A m h (Interior.G (Measure.lower p) m) i.G y

theorem same (σ : ℝ) :
    ChamberPressure.E ((rise v hp hh u).b σ) ((fall v hp hh u).b σ) = signed m σ i := by
  funext y
  unfold ChamberPressure.E signed
  change σ*patch p.A m h (Low.W (Measure.lower p) m) i.n.w y-
    σ*patch p.A m h (Low.U (Measure.lower p) m) i.s.w y=_
  by_cases ht : y ∈ Ioo (p.A-m) (p.A+h)
  · rcases le_or_gt y p.A with hl|hr
    · simp only [Patch.lower ht.1 hl,←Low.diff]; ring
    simp only [Patch.higher hr ht.2,ChamberRight.Pair.G,Pi.sub_apply]; ring
  simp only [Patch.outside u.pos hh ht,mul_zero,sub_zero]

include hp hh u v in
def pack (hσ : 0 < σ) (ht : p.A+h ≤ b)
    (hs : (∃ a, Tendsto i.n.w (𝓝[<] h) (𝓝 a) ∧ Tendsto i.s.w (𝓝[<] h) (𝓝 a)) ∨
      (p.A+h=b ∧ Nonempty (Wall (ChamberRight.drag p) (ChamberRight.force p) h))) :
    Bundle p (signed m σ i) (p.A-m) (p.A+h) b where
  f := (rise v hp hh u).b σ
  g := (fall v hp hh u).b σ
  same := same v hp hh u σ
  lo := bottom u
  sectionL := sub_lt_self _ u.pos
  sectionU := lt_add_of_pos_right _ hh
  top := ht
  rise := (rise v hp hh u).curve σ
  fall := (fall v hp hh u).curve σ
  signs y hy := by
    obtain ⟨hr,hw⟩ := (rise v hp hh u).pos σ hy
    obtain ⟨hf,hv⟩ := (fall v hp hh u).pos σ hy
    exact ⟨by simpa only [one_mul] using hr, by simpa only [neg_one_mul,neg_pos] using hf,hw hσ,hv hσ⟩
  start := by
    obtain ⟨x,hu,hv⟩ := Low.common u
    exact ⟨σ*x,(rise v hp hh u).bot σ hu,(fall v hp hh u).bot σ hv⟩
  stop := by
    rcases hs with ⟨a,hr,hf⟩|⟨he,⟨W⟩⟩
    · exact Or.inl ⟨σ*a,(rise v hp hh u).top σ hr,(fall v hp hh u).top σ hf⟩
    exact Or.inr ⟨he,(rise v hp hh u).saddle W i.n rfl σ,(fall v hp hh u).saddle W i.s rfl σ,
      (rise v hp hh u).guard W i.n rfl hσ,(fall v hp hh u).guard W i.s rfl hσ⟩
end Fits

variable {p : Params} {m h σ x b l t : ℝ} {Γ : Orbit} {c : Homoclinic p} {P : ℝ → ℝ} {r : ℝ}

theorem Bundle.pair {w : ℝ → ℝ} (v : Bundle p w l t b) :
    ChamberAscentRows.Pair p v.f v.g l t b := by
  refine ⟨v.lo,v.sectionL,v.sectionU,v.top,v.rise,v.fall,v.signs,v.start,?_⟩
  exact v.stop.imp_right (fun h => ⟨h.1,h.2.1,h.2.2.1⟩)

def orbit (u : ChamberLoopGeometry.Data Γ c) (hr : ReturnAt p.field Γ P r)
    (hn : deriv P r=1) (hs : 0 < σ) :
    Bundle p (fun y => σ*u.orbit y) (p.A-u.d.low) (p.A+u.d.high) (p.A+c.h) :=
  Fits.pack (inner_fits u hr hn) u.hp u.upper.pos u.inner hs
    (by linarith only [u.switch.1.1,u.switch.1.2]) (Or.inl (regular_end u.upper.datum u.hp))

def loop (u : ChamberLoopGeometry.Data Γ c) (hq : p.q ≠ -1) (hh : slope p (p.A+c.h)<0) (hs : 0 < σ) :
    Bundle p (fun y => σ*u.loop y) (p.A-c.M) (p.A+c.h) (p.A+c.h) :=
  Fits.pack (outer_fits u) u.hp (u.upper.pos.trans (u.switch.1.1.trans u.switch.1.2)) u.outer hs le_rfl
    (Or.inr ⟨rfl,wall u.hp hq (u.upper.pos.trans (u.switch.1.1.trans u.switch.1.2)) c.saddle hh⟩)

def positive_loop (u : ChamberLoopGeometry.Data Γ c) (ha : p.admissible) (hC : 0 < p.C) (hs : 0 < σ) :
    Bundle p (fun y => σ*u.loop y) (p.A-c.M) (p.A+c.h) (p.A+c.h) :=
  loop u (Positive.sink ha).ne ((Positive.slope_bound ha
    (lt_add_of_pos_right _ (u.upper.pos.trans (u.switch.1.1.trans u.switch.1.2)))).trans
      (mul_neg_of_neg_of_pos (neg_neg_of_pos (Positive.sink ha).kpos) hC)) hs

def negative_loop (u : ChamberLoopGeometry.Data Γ c) (hl : -1/2 < p.q) (hh : p.q < 0)
    (ht : 0 ≤ p.θ) (hα : 0 < p.α) (hr : ReturnAt p.field Γ P r) (hn : deriv P r=1) (hs : 0 < σ) :
    Bundle p (fun y => σ*u.loop y) (p.A-c.M) (p.A+c.h) (p.A+c.h) := by
  have hΓ : Γ ⊆ upperHalfPlane := by
    rw [←u.same]
    rintro _ ⟨y,rfl⟩
    exact u.d.pos y
  have hw := Negative.coefficients u.hp.1 hl hh ht hα hΓ hr hn
  exact loop u (Negative.sink hw).ne (Negative.slope_bound hw
    (lt_add_of_pos_right _ (u.upper.pos.trans (u.switch.1.1.trans u.switch.1.2)))) hs

theorem nonneg (u : ChamberLoopGeometry.Data Γ c) (y : ℝ) : 0 ≤ u.orbit y := by
  change 0 ≤ patch p.A u.d.low u.d.high (Interior.G (Measure.lower p) u.d.low) u.i.G y
  by_cases hy : y ∈ Ioo (p.A-u.d.low) (p.A+u.d.high)
  · exact (Patch.pos (fun _ hx => Interior.positive u.inner hx)
      (fun _ hx => Regular.positive u.upper.datum u.hp hx) hy).le
  rw [Patch.outside u.inner.pos u.upper.pos hy]

namespace Normalize
open ChamberAscent
variable {M m d S v : ℝ} {w : ℝ → ℝ}

theorem row (h : Row p.q p.A w M m d S) (hM : 0 < M) :
    Row p.q p.A (fun x => M⁻¹*w x) 1 (m/M) (d/M) (S/M) := by
  have hh := h.diff h M⁻¹ 0
  have he : combo w w M⁻¹ 0 = fun x => M⁻¹*w x := by funext x; unfold combo; ring
  rw [he] at hh
  simpa only [zero_mul,sub_zero,inv_mul_cancel₀ hM.ne',div_eq_inv_mul] using hh

theorem moment (h : Identity p.q p.A p.α p.β p.θ M m d S) (hM : 0 < M) :
    Identity p.q p.A p.α p.β p.θ 1 (m/M) (d/M) (S/M) := by
  unfold Identity at h ⊢
  field_simp
  linarith only [h]

/-- Moments of a normalized signed difference and the pole inequality. -/
structure Reads (p : Params) (v : ℝ) (w : ℝ → ℝ) where
  σ : ℝ
  pos : 0 < σ
  m : ℝ
  d : ℝ
  S : ℝ
  row : ChamberAscent.Row p.q p.A (fun y => σ*w y) 1 m d S
  moment : Identity p.q p.A p.α p.β p.θ 1 m d S
  pole : Kv p.q p.A v < S

def make (h : Row p.q p.A w M m d S) (i : Identity p.q p.A p.α p.β p.θ M m d S)
    (hM : 0 < M) (hp : Kv p.q p.A v*M < S) : Reads p v w :=
  ⟨M⁻¹,inv_pos.mpr hM,m/M,d/M,S/M,row h hM,moment i hM,(lt_div_iff₀ hM).mpr hp⟩

end Normalize

end

section

namespace Normalize
open ChamberAscent
variable {p : Params} {v : ℝ} {Γ : Orbit} {c : Homoclinic p} {P : ℝ → ℝ} {r : ℝ}

theorem both (u : ChamberLoopGeometry.Data Γ c) (ha : p.admissible) (hC : 0 < p.C)
    (hr : ReturnAt p.field Γ P r) (hn : deriv P r=1)
    (hw : ChamberAscent.Wall p.q p.A p.α p.β p.θ v) (hv : p.R (-v)=0) :
    (∃ i : Reads p v u.orbit, 0 < i.m) ∧ Nonempty (Reads p v u.loop) := by
  have hq : p.q < 1/2 := by linarith only [hw.q1]
  have hp : ChamberCollision.Basic p := ⟨u.hp.1,hw.q0,by linarith only [hq]⟩
  have hb : p.A+u.d.high < p.A+c.h := by linarith only [u.switch.1.1,u.switch.1.2]
  have hN : p.A < p.A+u.n := lt_add_of_pos_right _ (u.upper.pos.trans u.switch.1.1)
  constructor
  · let i := orbit u hr hn zero_lt_one
    obtain ⟨M,m,d,S,hR,hI⟩ := i.integral hp hq
    have hi : Row p.q p.A (E i.f i.g) M m d S := by rwa [i.same]
    obtain ⟨hM,hm,hP,_⟩ := i.pair.orbit hw hC hv c.saddle hb hi
    simp only [one_mul] at hR
    exact ⟨make hR hI hM hP,div_pos hm hM⟩
  let o := positive_loop u ha hC zero_lt_one
  obtain ⟨M,m,d,S,hR,hI⟩ := o.integral hp hq
  have ho : Row p.q p.A (E o.f o.g) M m d S := by rwa [o.same]
  have h₀ : OneSwitch (p.A+u.n) (E o.f o.g) := by
    rw [o.same]
    exact (u.scaled (τ := 1) zero_lt_one).1
  obtain ⟨h₁,h₂,h₃⟩ := h₀
  obtain ⟨hM,hP,_⟩ := o.pair.loop hw hC hv c.saddle ho hN h₁ h₂ h₃
  simp only [one_mul] at hR
  exact ⟨make hR hI hM hP⟩

def Complete (u : ChamberLoopGeometry.Data Γ c) (v : ℝ) : Prop :=
  ∃ i : Reads p v u.orbit, ∃ o : Reads p v u.loop, 0 < i.m ∧
    ∀ b₀ c₀ : ℝ, 0 < c₀ →
      let bi := b₀+c₀*i.S
      let bo := b₀+c₀*o.S
      let bn := b₀+c₀*Kv p.q p.A v
      det bi bo bn i.m o.m v < 0 ∧
      ∃ s : ℝ, 0 < s ∧ ∀ z : ℝ, |z| < s → ∃ t j : ℝ,
        -bi+t*i.m+j=0 ∧ 0 < -bo+t*o.m+j ∧ -bn-t*v+j=z

theorem simultaneous (u : ChamberLoopGeometry.Data Γ c) (ha : p.admissible) (hC : 0 < p.C)
    (hr : ReturnAt p.field Γ P r) (hn : deriv P r=1)
    (hw : ChamberAscent.Wall p.q p.A p.α p.β p.θ v) (hv : p.R (-v)=0) :
    Complete u v := by
  obtain ⟨⟨i,hμ⟩,⟨o⟩⟩ := both u ha hC hr hn hw hv
  exact ⟨i,o,hμ,u.simultaneous o.pos hw i.row o.row i.moment o.moment i.pole o.pole hμ⟩

/-- Physical trajectories and the algebraic wall hypotheses suffice
for the determinant test. No pressure or integrability hypotheses. -/
theorem physical (hp : p.indefinite) {m : Plane} (hm : p.field.attractingFocus m)
    (hy : 0 < m.2) (hΓ : Γ ∈ p.field.nest m) (hr : ReturnAt p.field Γ P r) (hn : deriv P r=1)
    (c : Homoclinic p) (hc : ∀ z ∈ Γ, z.2 ∈ Ioo (p.A-c.M) (p.A+c.h))
    (hw : ChamberAscent.Wall p.q p.A p.α p.β p.θ v) (hv : p.R (-v)=0) :
    ∃ u : ChamberLoopGeometry.Data Γ c, Complete u v := by
  obtain ⟨u⟩ := positive_link hp hm hy hΓ hr hn hc
  have hu := (ChamberHigh.indefinite_sink hp hm hy hΓ hr hn.le).1
  exact ⟨u,simultaneous u hu hp.2.1 hr hn hw hv⟩

/-- The unconditional determinant and pressure conclusions use a
neutral periodic orbit, a monotone enclosing homoclinic trajectory,
and the negative double root. -/
theorem collision (hp : p.indefinite) {z : Plane}
    (heq : p.field.eval z=0) (hsink : p.field.trace z<0) (hy : 0 < z.2)
    (hsur : Surrounds Γ z) (hr : ReturnAt p.field Γ P r) (hn : deriv P r=1)
    (c : Homoclinic p) (hc : ∀ x ∈ Γ, x.2 ∈ Ioo (p.A-c.M) (p.A+c.h))
    (hv : 0 < v) (hr₀ : p.R (-v)=0) (hr₁ : deriv p.R (-v)=0) :
    ∃ u : ChamberLoopGeometry.Data Γ c, Complete u v := by
  have hm : p.field.attractingFocus z := by
    obtain ⟨y,hy',hmv,⟨T,hT,hper⟩,hg⟩ := hr.periodic
    let L : Loop p.field := ⟨y,hy',hmv,T,hT,hper⟩
    exact ⟨enclosed_good (L:=L) (hg.symm ▸ hsur) heq,hsink⟩
  have hΓ := ChamberCollision.sink_cycle (Confinement.horiz p) hm hsur hr.periodic
  have hw := ChamberAscentBridge.of_return hp heq hsink hy hsur hr hn.le hv hr₀ hr₁
  exact physical hp hm hy hΓ hr hn c hc hw hr₀

end Normalize

end

end ChamberBranches
