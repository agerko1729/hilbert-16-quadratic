/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Local copy of ChamberRightClock.lean from the manuscript archive.
   Only imports have been renamed. -/
import StrandRefLeftClock261

/-!
Weight ratio for an enclosing homoclinic orbit and a neutral orbit.
The coordinate x is distance in ordinate from the damping section,
on either wing. The physical hypotheses of the final theorem are
the strict coefficient range, a first return of multiplier one and
one homoclinic trajectory with strictly enclosing extremal ordinates.

For the outer trajectory the proof constructs the two section crossings,
checks the energy transfer through the reflected shot chart and
differentiates the inverse of the actual infinite-flight clocks.
The construction of the reflected finite shots adapts the analogous
one for a periodic orbit in FourCycles.SaddleShot from
agerko1729/hilbert-16-quadratic, commit
6d37592575d94f88fe62dfdfc4c5bff25506a7fd.
-/

open Set Filter FourCycles
open scoped Topology ContDiff
noncomputable section
namespace ChamberRight
variable {a W : ℝ → ℝ} {h j x : ℝ}


/-- One leg of the upper excursion in the regular row coordinate.
The weight may diverge at its terminal point. -/
structure Leg (a W : ℝ → ℝ) (h j : ℝ) where
  v : ℝ → ℝ
  w : ℝ → ℝ
  cont : ContinuousOn v (Icc 0 h)
  positive : ∀ x ∈ Ico 0 h, 0 < v x
  stop : v h = 0
  wc : ContinuousOn w (Ico 0 h)
  wp : ∀ x ∈ Ico 0 h, 0 < w x
  vd : ∀ x ∈ Ioo 0 h, HasDerivAt v (a x*(j-W x/v x)) x
  wd : ∀ x ∈ Ioo 0 h, HasDerivAt w (-j*a x*w x/v x) x

structure Restoring (a W : ℝ → ℝ) (h : ℝ) : Prop where
  drag : ∀ x ∈ Ioo 0 h, 0 < a x
  force : ∀ x ∈ Ioo 0 h, 0 < W x
  fall : AntitoneOn W (Ioo 0 h)

theorem Restoring.mono (H : Restoring a W h) {i : ℝ} (hi : i ≤ h) : Restoring a W i :=
  ⟨fun y hy => H.drag y ⟨hy.1,hy.2.trans_le hi⟩,
   fun y hy => H.force y ⟨hy.1,hy.2.trans_le hi⟩,H.fall.mono (Ioo_subset_Ioo_right hi)⟩

namespace Leg

variable (v : Leg a W h j)

def X (x : ℝ) := v.w x/v.v x

theorem Xpos (hx : x ∈ Ico 0 h) : 0 < v.X x :=
  div_pos (v.wp _ hx) (v.positive _ hx)

theorem Xcont : ContinuousOn v.X (Ico 0 h) :=
  v.wc.div (v.cont.mono Ico_subset_Icc_self) (fun x hx => (v.positive x hx).ne')

theorem log_d (hx : x ∈ Ioo 0 h) :
    HasDerivAt (fun y => Real.log (v.X y))
      (a x * (-2*j/v.v x+W x/(v.v x)^2)) x := by
  have hm := Ioo_subset_Ico_self hx
  have hp := (v.positive _ hm).ne'
  have hw := (v.wp _ hm).ne'
  refine (((v.wd _ hx).fun_div (v.vd _ hx) hp).log (div_ne_zero hw hp)).congr_deriv ?_
  field_simp
  ring

/-- Multiplying the gap to a constant barrier by the decaying weight
allows weak decrease of W and does not need a bound on W' at the launch. -/
theorem below (n : Leg a W h 1) (H : Restoring a W h) (hx : x ∈ Ioo 0 h) : n.v x < W x := by
  by_contra! hn
  have hw := H.force x hx
  have hy₀ : W x/2 ∈ Ioo (n.v h) (n.v x) := by rw [n.stop]; constructor <;> linarith
  obtain ⟨y,hy,he⟩ := intermediate_value_Ioo' hx.2.le (n.cont.mono (Icc_subset_Icc_left hx.1.le)) hy₀
  let f := fun t => n.w t*(n.v t-W x)
  have hs : Icc x y ⊆ Ioo 0 h := fun _ ht => ⟨hx.1.trans_le ht.1,ht.2.trans_lt hy.2⟩
  have hd (t : ℝ) (ht : t ∈ Icc x y) :
      HasDerivAt f (a t*n.w t*(W x-W t)/n.v t) t := by
    have hm := hs ht
    have hp := (n.positive _ (Ioo_subset_Ico_self hm)).ne'
    refine ((n.wd _ hm).mul ((n.vd _ hm).sub_const _)).congr_deriv ?_
    field_simp
    ring
  have hh : MonotoneOn f (Icc x y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t ht => (hd _ ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd _ (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    have hu := interior_subset ht
    have hm := hs hu
    rw [(hd t hu).deriv]
    exact div_nonneg (mul_nonneg (mul_pos (H.drag _ hm) (n.wp _ (Ioo_subset_Ico_self hm))).le
      (sub_nonneg.mpr (H.fall hx hm hu.1))) (n.positive _ (Ioo_subset_Ico_self hm)).le
  have hi := hh (left_mem_Icc.mpr hy.1.le) (right_mem_Icc.mpr hy.1.le) hy.1.le
  have hl : 0 ≤ f x := mul_nonneg (n.wp _ (Ioo_subset_Ico_self hx)).le (sub_nonneg.mpr hn)
  have hr : f y < 0 := mul_neg_of_pos_of_neg (n.wp _ ⟨(hx.1.trans hy.1).le,hy.2⟩)
    (by rw [he]; linarith)
  exact hr.not_ge (hl.trans hi)

theorem speeds {l : ℝ} (i : Leg a W l j) (o : Leg a W h j) (hl : l ≤ h)
    (H : Restoring a W h) (h₀ : i.v 0 < o.v 0) (hx : x ∈ Ico 0 l) : i.v x < o.v x := by
  let f := o.v-i.v
  have hp : 0 < f 0 := sub_pos.mpr h₀
  have hc : ContinuousOn f (Icc 0 x) := (o.cont.mono (Icc_subset_Icc_right (hx.2.le.trans hl))).sub
    (i.cont.mono (Icc_subset_Icc_right hx.2.le))
  have hd (t : ℝ) (ht : t ∈ Ioo 0 x) : HasDerivAt (fun y => f y ^ 2)
      (2*a t*W t*f t^2/(o.v t*i.v t)) t := by
    have hm : t ∈ Ioo 0 l := ⟨ht.1,ht.2.trans hx.2⟩
    have hu := (Ioo_subset_Ioo_right hl) hm
    refine (((o.vd _ hu).sub (i.vd _ hm)).pow 2).congr_deriv ?_
    have hv := (i.positive _ (Ioo_subset_Ico_self hm)).ne'
    have hw := (o.positive _ (Ioo_subset_Ico_self hu)).ne'
    dsimp [f]
    field_simp
    ring
  have hf : MonotoneOn (fun y => f y^2) (Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hc.pow 2)
    · rw [interior_Icc]; exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t ht
    change 0 ≤ deriv (fun y => f y ^ 2) t
    rw [(hd _ ht).deriv]
    have hm : t ∈ Ioo 0 l := ⟨ht.1,ht.2.trans hx.2⟩
    have hu := (Ioo_subset_Ioo_right hl) hm
    have ha := H.drag t hu
    have hW := H.force t hu
    have hv := i.positive _ (Ioo_subset_Ico_self hm)
    have hw := o.positive _ (Ioo_subset_Ico_self hu)
    positivity
  by_contra! hn
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc' hx.1 hc ⟨sub_nonpos.mpr hn,hp.le⟩
  have hh := hf ⟨le_rfl,hx.1⟩ hy hy.1
  change f 0^2 ≤ f y^2 at hh
  rw [he] at hh
  nlinarith only [hh,hp]

theorem log_order {l : ℝ} (i : Leg a W l j) (o : Leg a W h j) (hl : l ≤ h)
    (H : Restoring a W h) (h₀ : i.v 0 < o.v 0) (hb : ∀ t ∈ Ioo 0 l, j*o.v t < W t) :
    StrictMonoOn (fun x => Real.log (i.X x)-Real.log (o.X x)) (Ico 0 l) := by
  have hc := (i.Xcont.log (fun t ht => (i.Xpos ht).ne')).sub
    ((o.Xcont.log (fun t ht => (o.Xpos ht).ne')).mono (Ico_subset_Ico_right hl))
  apply strictMonoOn_of_deriv_pos (convex_Ico _ _) hc
  rw [interior_Ico]
  intro t ht
  have hm := (Ioo_subset_Ioo_right hl) ht
  have hs := i.speeds o hl H h₀ (Ioo_subset_Ico_self ht)
  have hi := i.positive _ (Ioo_subset_Ico_self ht)
  have ho := o.positive _ (Ioo_subset_Ico_self hm)
  have hv := one_div_lt_one_div_of_lt hi hs
  have hw := mul_lt_mul_of_pos_left hv (H.force _ hm)
  have hj : j < W t*(1/o.v t) := by simpa only [div_eq_mul_inv,one_mul] using (lt_div_iff₀ ho).mpr (hb _ ht)
  rw [((i.log_d ht).sub (o.log_d hm)).deriv,←mul_sub]
  apply mul_pos (H.drag t hm)
  have hu := mul_pos (sub_pos.mpr hv)
    (show 0 < W t*(1/i.v t)+W t*(1/o.v t)-2*j by linarith only [hw,hj])
  convert hu using 1
  field_simp
  ring

end Leg

section

structure Pair (a W : ℝ → ℝ) (h : ℝ) where
  n : Leg a W h 1
  s : Leg a W h (-1)
  start : n.w 0-s.w 0=1

namespace Pair
variable (p : Pair a W h)
def G := p.n.w-p.s.w
def pressure := p.n.X+p.s.X

theorem order (H : Restoring a W h) (hx : x ∈ Ico 0 h) : p.n.v x < p.s.v x := by
  let f := p.s.v^2-p.n.v^2
  have hm : StrictAntiOn f (Icc 0 h) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) ((p.s.cont.pow 2).sub (p.n.cont.pow 2))
    rw [interior_Icc]
    intro t ht
    have hu := Ioo_subset_Ico_self ht
    have hs := p.s.positive _ hu
    have hn := p.n.positive _ hu
    have hd : HasDerivAt f (-2*a t*(p.s.v t+p.n.v t)) t := by
      refine (((p.s.vd _ ht).pow 2).sub ((p.n.vd _ ht).pow 2)).congr_deriv ?_
      dsimp
      field_simp
      ring
    change deriv f t < 0
    rw [hd.deriv]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (H.drag _ ht)) (add_pos hs hn)
  have he := hm (Ico_subset_Icc_self hx) ⟨hx.1.trans hx.2.le,le_rfl⟩ hx.2
  change p.s.v h^2-p.n.v h^2<p.s.v x^2-p.n.v x^2 at he
  rw [p.s.stop,p.n.stop,sub_self] at he
  exact (sq_lt_sq₀ (p.n.positive _ hx).le (p.s.positive _ hx).le).mp (sub_pos.mp he)

theorem weight (H : Restoring a W h) (hx : x ∈ Ico 0 h) (hg : 0 ≤ p.G x) :
    p.s.X x < p.n.X x := by
  have ha : p.s.w x ≤ p.n.w x := sub_nonneg.mp hg
  have hb := p.order H hx
  unfold Leg.X
  exact (div_lt_div_of_pos_left (p.s.wp _ hx) (p.n.positive _ hx) hb).trans_le
    (div_le_div_of_nonneg_right ha (p.n.positive _ hx).le)

theorem Ppos (hx : x ∈ Ico 0 h) : 0 < p.pressure x := add_pos (p.n.Xpos hx) (p.s.Xpos hx)
theorem Gc : ContinuousOn p.G (Ico 0 h) := p.n.wc.sub p.s.wc
theorem Gd (hx : x ∈ Ioo 0 h) : HasDerivAt p.G (-a x*p.pressure x) x := by
  refine ((p.n.wd _ hx).sub (p.s.wd _ hx)).congr_deriv ?_
  unfold pressure Leg.X
  simp only [Pi.add_apply]
  ring

theorem Gfall (H : Restoring a W h) : StrictAntiOn p.G (Ico 0 h) := by
  apply strictAntiOn_of_deriv_neg (convex_Ico _ _) p.Gc
  rw [interior_Ico]
  intro y hy
  rw [(p.Gd hy).deriv]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (H.drag _ hy)) (p.Ppos (Ioo_subset_Ico_self hy))

end Pair

structure Comparison {l h : ℝ} (i : Pair a W l) (o : Pair a W h) : Prop where
  force : Restoring a W h
  lo : 0 < l
  lt : l < h
  n : i.n.v 0 < o.n.v 0
  s : i.s.v 0 < o.s.v 0
  X : o.n.X 0 < i.n.X 0
  XY : o.n.X 0*o.s.X 0 < i.n.X 0*i.s.X 0
  inner : ∀ x ∈ Ico 0 l, 0 < i.G x

namespace Comparison
variable {l : ℝ} {i : Pair a W l} {o : Pair a W h} (c : Comparison i o)
include c

theorem weights (hx : x ∈ Ico 0 l) :
    o.n.X x < i.n.X x ∧ o.n.X x*o.s.X x < i.n.X x*i.s.X x := by
  have hs : ∀ y ∈ Ioo 0 l, (-1)*o.s.v y < W y := by
    intro t ht
    have hm := (Ioo_subset_Ioo_right c.lt.le) ht
    exact (mul_neg_of_neg_of_pos (by norm_num) (o.s.positive _ (Ioo_subset_Ico_self hm))).trans
      (c.force.force _ hm)
  have hn : ∀ y ∈ Ioo 0 l, 1*o.n.v y < W y := by
    intro t ht
    rw [one_mul]
    exact o.n.below c.force ((Ioo_subset_Ioo_right c.lt.le) ht)
  have hi := left_mem_Ico.mpr c.lo
  have ho := left_mem_Ico.mpr (c.lo.trans c.lt)
  have hu := (Ico_subset_Ico_right c.lt.le) hx
  have h₁ := (i.n.log_order o.n c.lt.le c.force c.n hn).monotoneOn hi hx hx.1
  have h₂ := (i.s.log_order o.s c.lt.le c.force c.s hs).monotoneOn hi hx hx.1
  constructor
  · apply (Real.log_lt_log_iff (o.n.Xpos hu) (i.n.Xpos hx)).mp
    linarith only [h₁,Real.log_lt_log (o.n.Xpos ho) c.X]
  apply (Real.log_lt_log_iff (mul_pos (o.n.Xpos hu) (o.s.Xpos hu)) (mul_pos (i.n.Xpos hx) (i.s.Xpos hx))).mp
  have hd := Real.log_lt_log (mul_pos (o.n.Xpos ho) (o.s.Xpos ho)) c.XY
  rw [Real.log_mul (o.n.Xpos ho).ne' (o.s.Xpos ho).ne',Real.log_mul (i.n.Xpos hi).ne' (i.s.Xpos hi).ne'] at hd
  rw [Real.log_mul (o.n.Xpos hu).ne' (o.s.Xpos hu).ne',Real.log_mul (i.n.Xpos hx).ne' (i.s.Xpos hx).ne']
  linarith only [h₁,h₂,hd]

theorem pressure (hx : x ∈ Ico 0 l) (hg : 0 ≤ o.G x) : o.pressure x < i.pressure x := by
  have hm := (Ico_subset_Ico_right c.lt.le) hx
  obtain ⟨h₁,h₂⟩ := c.weights hx
  have hp := o.weight c.force hm hg
  apply lt_of_mul_lt_mul_right _ (i.n.Xpos hx).le
  change (o.n.X x+o.s.X x)*i.n.X x < (i.n.X x+i.s.X x)*i.n.X x
  nlinarith only [h₂,mul_pos (sub_pos.mpr h₁) (sub_pos.mpr (hp.trans h₁))]

theorem gap_mono (hx : x ∈ Ico 0 l) (hg : 0 ≤ o.G x) :
    StrictMonoOn (o.G-i.G) (Icc 0 x) := by
  have hs : Icc 0 x ⊆ Ico 0 l := fun _ hu => ⟨hu.1,hu.2.trans_lt hx.2⟩
  have ht := hs.trans (Ico_subset_Ico_right c.lt.le)
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) ((o.Gc.mono ht).sub (i.Gc.mono hs))
  rw [interior_Icc]
  intro t hu
  have hm := Ioo_subset_Icc_self hu
  have hn : 0 ≤ o.G t := hg.trans (o.Gfall c.force (ht hm) (ht (right_mem_Icc.mpr hx.1)) hu.2).le
  rw [((o.Gd ⟨hu.1,(ht hm).2⟩).sub (i.Gd ⟨hu.1,(hs hm).2⟩)).deriv,sub_pos]
  exact mul_lt_mul_of_neg_left (c.pressure (hs hm) hn) (neg_neg_of_pos (c.force.drag t ⟨hu.1,(ht hm).2⟩))

theorem open_positive (hx : x ∈ Ico 0 l) : 0 < o.G x := by
  by_contra! hn
  have hs : Icc 0 x ⊆ Ico 0 l := fun _ hu => ⟨hu.1,hu.2.trans_lt hx.2⟩
  have h₀ : o.G 0 = 1 := o.start
  have h₁ : i.G 0 = 1 := i.start
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hx.1
    (o.Gc.mono (hs.trans (Ico_subset_Ico_right c.lt.le))) ⟨hn,by rw [h₀]; norm_num⟩
  have hm := (c.gap_mono (hs ht) he.ge).monotoneOn ⟨le_rfl,ht.1⟩ ⟨ht.1,le_rfl⟩ ht.1
  simp only [Pi.sub_apply,h₀,h₁,he] at hm
  linarith only [c.inner _ (hs ht),hm]

theorem gap : StrictMonoOn (o.G-i.G) (Ico 0 l) :=
  fun _ hx _ hy hxy => c.gap_mono hy (c.open_positive hy).le ⟨hx.1,hxy.le⟩ ⟨hy.1,le_rfl⟩ hxy

theorem ahead (hx : x ∈ Ioo 0 l) : i.G x < o.G x := by
  have hm := c.gap (left_mem_Ico.mpr c.lo) (Ioo_subset_Ico_self hx) hx.1
  have h₀ : o.G 0 = 1 := o.start
  have h₁ : i.G 0 = 1 := i.start
  simpa only [Pi.sub_apply,h₀,h₁,sub_self,sub_pos] using hm

theorem terminal : 0 < o.G l := by
  by_contra! hn
  obtain ⟨t,ht,hlt⟩ := exists_between c.lo
  have hu : t ∈ Ico 0 l := ⟨ht.le,hlt⟩
  have hv := c.ahead ⟨ht,hlt⟩
  have hp : o.G t-i.G t ∈ Ioo (o.G l) (o.G t) :=
    ⟨hn.trans_lt (sub_pos.mpr hv),sub_lt_self _ (c.inner _ hu)⟩
  obtain ⟨y,hy,he⟩ := intermediate_value_Ioo' hlt.le (o.Gc.mono
    (fun _ hx => ⟨ht.le.trans hx.1,hx.2.trans_lt c.lt⟩)) hp
  have hw : y ∈ Ico 0 l := ⟨(ht.trans hy.1).le,hy.2⟩
  have ha := c.gap hu hw hy.1
  simp only [Pi.sub_apply,he] at ha
  linarith only [ha,c.inner _ hw]

theorem ratio : StrictMonoOn (fun x => o.G x/i.G x) (Ico 0 l) := by
  intro x hx y hy hxy
  have hs := c.gap hx hy hxy
  have hp := c.gap.monotoneOn (left_mem_Ico.mpr c.lo) hx hx.1
  have h₀ : o.G 0 = 1 := o.start
  have h₁ : i.G 0 = 1 := i.start
  simp only [Pi.sub_apply,h₀,h₁,sub_self] at hp hs
  have hf := i.Gfall (c.force.mono c.lt.le) hx hy hxy
  apply (div_lt_div_iff₀ (c.inner _ hx) (c.inner _ hy)).mpr
  nlinarith only [mul_nonneg hp (sub_nonneg.mpr hf.le),mul_lt_mul_of_pos_right hs (c.inner _ hx)]

end Comparison

end

section

open Response Flight Saddle

def drag (p : Params) (x : ℝ) := heightD p (p.A+x)
def force (p : Params) (x : ℝ) := Saddle.W p (p.A+x)

theorem restoring {p : Params} (u : ChamberLeft.Sink p)
    (hR : ∀ y ∈ Ioo p.A (p.A+h), p.R y < 0) (hd : ∀ y ∈ Ioo p.A (p.A+h), slope p y ≤ 0) :
    Restoring (drag p) (force p) h := by
  have hy (t : ℝ) (ht : t ∈ Ioo 0 h) : p.A+t ∈ Ioo p.A (p.A+h) :=
    ⟨lt_add_of_pos_right _ ht.1,add_lt_add_right ht.2 _⟩
  have ha (t : ℝ) (ht : t ∈ Ioo 0 h) : 0 < drag p t :=
    heightD_right p (add_pos u.A ht.1) (hy t ht).1
  refine ⟨ha,?_,?_⟩
  · intro t ht
    have hs := S_pos p (add_pos u.A ht.1)
    have hr := hR _ (hy t ht)
    exact div_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos hs) hr)
      (mul_pos (sub_pos.mpr (hy t ht).1) (add_pos zero_lt_one (add_pos u.A ht.1)))
  have hf (t : ℝ) (ht : t ∈ Ioo 0 h) : HasDerivAt (force p) (slope p (p.A+t)*drag p t) t :=
    ((W_deriv_all p u.range u.ne (add_pos u.A ht.1) (hy _ ht).1.ne').comp t
      ((hasDerivAt_id' t).const_add p.A)).congr_deriv (mul_one _)
  apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _) (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt)
  intro t ht
  have hu := interior_subset ht
  rw [(hf t hu).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (hd _ (hy _ hu)) (ha t hu).le

/-- The section data of the upper pair are read from a lower excursion. -/
structure Start (c : Pair a W h) (E N e : ℝ) : Prop where
  n : c.n.v 0 = Real.sqrt (2*N)
  s : c.s.v 0 = Real.sqrt (2*E)
  up : c.n.w 0 = 1/(1-e)
  down : c.s.w 0 = e/(1-e)

namespace Regular

variable {M τ : ℝ → ℝ} {E : ℝ} {p : Params}
  (d : (Measure.upper p).Data M τ E h)

def e (τ : ℝ → ℝ) (E : ℝ) := Real.exp (-τ E)
def C (τ : ℝ → ℝ) (E : ℝ) := e τ E/(1-e τ E)

include d in
theorem margin : 0 < 1-e τ E := by
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos d.v.duration_pos))

include d in
theorem Cpos : 0 < C τ E := div_pos (Real.exp_pos _) (margin d)

theorem rows (hp : p.saddleRange) (hx : x ∈ Ioo 0 h) :
    d.v.a x = drag p x ∧ d.v.b x = -drag p x*force p x := by
  have he : (Measure.upper p).y x = p.A+x := by change p.A+1*x=_; ring
  have hy : p.A < (Measure.upper p).y x := by rw [he]; exact lt_add_of_pos_right _ hx.1
  have ha : d.v.a x = drag p x := by
    rw [Measure.drag d hp rfl (hp.1.trans hy),he,show (Measure.upper p).e=1 from rfl,mul_one]
    rfl
  have hb := Measure.force d hp rfl (hp.1.trans hy) hy.ne'
  rw [Traversal.force,he,ha] at hb
  have hu : drag p x ≠ 0 := (heightD_right p (add_pos hp.1 hx.1) (lt_add_of_pos_right _ hx.1)).ne'
  exact ⟨ha,by unfold force; linarith only [(div_eq_iff hu).mp hb]⟩

/-- The reciprocal launch derivative is the physical integrating
factor on each leg, up to a common constant. -/
def leg (hp : p.saddleRange) (f : Family) (k : ℝ → ℝ)
    (hc : ContinuousOn (fun x => f (E,x)) (Icc 0 d.v.h)) (hs : f (E,d.v.h)=0)
    (hl : ∀ x ∈ Ico 0 d.v.h, Law f k d.v.b (E,x) ∧ 0 < D f (E,x))
    (he : ∀ x, k x = j*d.v.a x) : Leg (drag p) (force p) h j where
  v x := speed f (E,x)
  w x := C τ E / D f (E,x)
  cont := by rw [←d.height]; exact (continuousOn_const.mul hc).sqrt
  positive x hx := (hl _ (by rwa [d.height])).1.positive
  stop := by unfold speed; rw [←d.height,hs,mul_zero,Real.sqrt_zero]
  wc x hx := by
    obtain ⟨hw,hk⟩ := hl x (by rwa [d.height])
    exact (continuousAt_const.div hw.label.continuousAt hk.ne').continuousWithinAt
  wp x hx := div_pos (Cpos d) (hl _ (by rwa [d.height])).2
  vd x hx := by
    obtain ⟨hw,_⟩ := hl x (by rw [d.height]; exact Ioo_subset_Ico_self hx)
    obtain ⟨h₁,h₂⟩ := rows d hp hx
    have hv := hw.positive.ne'
    refine ((hw.kinetic.const_mul 2).sqrt (mul_ne_zero two_ne_zero hw.pos.ne')).congr_deriv ?_
    change (2*(k x*speed f (E,x)+d.v.b x))/(2*speed f (E,x))=_
    rw [he,h₁,h₂]
    field_simp
    ring
  wd x hx := by
    obtain ⟨hw,hk⟩ := hl x (by rw [d.height]; exact Ioo_subset_Ico_self hx)
    refine ((hasDerivAt_const _ _).fun_div hw.label hk.ne').congr_deriv ?_
    have hv := hw.positive.ne'
    rw [he,(rows d hp hx).1]
    field_simp
    ring

def up (hp : p.saddleRange) : Leg (drag p) (force p) h 1 :=
  leg d hp d.v.g d.v.a d.v.energies.2
    (by rw [d.v.energy_g (right_mem_Icc.mpr d.v.pos.le),energy,←d.v.turn,d.v.rest]; norm_num)
    (fun _ hx => ⟨(d.v.right hx).1,(d.v.variations hx).2⟩) (fun _ => (one_mul _).symm)

def down (hp : p.saddleRange) : Leg (drag p) (force p) h (-1) :=
  leg d hp d.v.f (-d.v.a) d.v.energies.1
    (by rw [d.v.energy_f (right_mem_Icc.mpr d.v.pos.le),energy,d.v.rest]; norm_num)
    (fun _ hx => ⟨(d.v.left hx).1,(d.v.variations hx).1⟩) (fun _ => (neg_one_mul _).symm)

theorem weights (hp : p.saddleRange) :
    (up d hp).w 0 = 1/(1-e τ E) ∧ (down d hp).w 0 = C τ E := by
  have hz := left_mem_Ico.mpr d.v.pos
  have hf := (jets (d.v.left hz).1.smooth d.v.initial).1
  have hg := (jets (d.v.right hz).1.smooth d.v.final).1
  change C τ E / D d.v.g (E,0) = 1/(1-e τ E) ∧ C τ E / D d.v.f (E,0) = C τ E
  rw [hg,hf,deriv_id,d.v.multiplier.eq_of_nhds,div_one]
  refine ⟨?_,rfl⟩
  have hm := (margin d).ne'
  have hp' : e τ E ≠ 0 := Real.exp_ne_zero _
  change (e τ E/(1-e τ E))/(e τ E) = _
  field_simp

def pair (hp : p.saddleRange) : Pair (drag p) (force p) h where
  n := up d hp
  s := down d hp
  start := by
    rw [(weights d hp).1,(weights d hp).2,C,←sub_div,div_self (margin d).ne']

theorem initial (hp : p.saddleRange) : Start (pair d hp) E (M E) (e τ E) := by
  refine ⟨?_,?_,(weights d hp).1,(weights d hp).2⟩
  · change Real.sqrt (2*d.v.g (E,0)) = _
    rw [show d.v.g (E,0)=M E from d.v.final.eq_of_nhds]
  change Real.sqrt (2*d.v.f (E,0)) = _
  rw [show d.v.f (E,0)=E from d.v.initial.eq_of_nhds]

theorem positive (hp : p.saddleRange) (hx : x ∈ Ico 0 h) : 0 < (pair d hp).G x := by
  have hm : x ∈ Ico 0 d.v.h := by rwa [d.height]
  have ht := d.v.decreasing (Ico_subset_Icc_self hm) (right_mem_Icc.mpr d.v.pos.le) hm.2
  rw [d.v.stop,d.v.t_eq hm] at ht
  have k := d.v.branches hm
  have he : D d.v.g (E,x) < D d.v.f (E,x) := by
    have hu := Real.exp_lt_exp.mpr ht
    rw [Real.exp_zero,k.exponential] at hu
    exact (one_lt_div k.dg).mp hu
  exact sub_pos.mpr (div_lt_div_of_pos_left (Cpos d) k.dg he)

end Regular

end

section

open Response Saddle
variable {p : Params}
/-- A physical separatrix parametrized from the damping section.
The argument j*t uses the original time for the rising branch,
and reversed time on the falling one. -/
structure Ray (p : Params) (h j : ℝ) where
  z : ℝ → Plane
  sign : j^2=1
  ode : ∀ t, 0 ≤ t → HasDerivAt z (p.field.eval (z (j*t))) (j*t)
  start : (z 0).2 = p.A
  advance : ∀ t, 0 ≤ t → 0 < j*(p.field.eval (z (j*t))).2
  stop : Tendsto (fun t => z (j*t)) atTop (𝓝 (p.xNull (p.A+h),p.A+h))

namespace Ray
variable (r : Ray p h j) {t : ℝ}

def zt (t : ℝ) := r.z (j*t)
def row (t : ℝ) := (r.zt t).2-p.A
def time := Function.invFunOn r.row (Ici 0)
def side (p : Params) := upperSide (chart p) p.A
def velocity (t : ℝ) := j*(side p).v (r.zt t)
def speed (x : ℝ) := if x=h then 0 else r.velocity (r.time x)

theorem dz (ht : 0 ≤ t) : HasDerivAt r.zt (j • p.field.eval (r.zt t)) t :=
  ((r.ode t ht).scomp t ((hasDerivAt_id' t).const_mul j)).congr_deriv (by rw [mul_one]; rfl)

theorem drow (ht : 0 ≤ t) : HasDerivAt r.row (j*(p.field.eval (r.zt t)).2) t :=
  (r.dz ht).snd.sub_const _

theorem zero : r.row 0=0 := by simp [row,zt,r.start]
theorem rc : ContinuousOn r.row (Ici 0) := fun _ ht => (r.drow ht).continuousAt.continuousWithinAt
theorem rise : StrictMonoOn r.row (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) r.rc
  intro t ht
  rw [(r.drow (interior_subset ht)).deriv]
  exact r.advance _ (interior_subset ht)
theorem limit : Tendsto r.row atTop (𝓝 h) := by
  have hh := (continuous_snd.tendsto (p.xNull (p.A+h),p.A+h)).comp r.stop
  simpa only [Function.comp_apply,add_sub_cancel_left] using! hh.sub_const p.A

theorem image (ht : 0 ≤ t) : r.row t ∈ Ico 0 h := by
  have hn := r.rise.monotoneOn (mem_Ici.mpr le_rfl) ht ht
  rw [r.zero] at hn
  have hu := ht.trans (lt_add_one t).le
  have he := r.rise ht hu (lt_add_one t)
  refine ⟨hn,he.trans_le (ge_of_tendsto r.limit ?_)⟩
  filter_upwards [eventually_ge_atTop (t+1)] with s hs
  exact r.rise.monotoneOn hu (hu.trans hs) hs

include r in
theorem high : 0 < h := by simpa only [r.zero] using (r.image le_rfl).2

theorem onto : SurjOn r.row (Ici 0) (Ico 0 h) := by
  intro x hx
  obtain ⟨t,ht,hu⟩ := ((eventually_ge_atTop (0:ℝ)).and (r.limit.eventually (Ioi_mem_nhds hx.2))).exists
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc ht (r.rc.mono Icc_subset_Ici_self)
    ⟨r.zero.trans_le hx.1,hu.le⟩
  exact ⟨s,hs.1,he⟩

theorem clock (hx : x ∈ Ico 0 h) : 0 ≤ r.time x := r.onto.mapsTo_invFunOn hx
theorem section_row (hx : x ∈ Ico 0 h) : r.row (r.time x) = x := r.onto.rightInvOn_invFunOn hx
theorem time_zero : r.time 0=0 := by
  have h₀ := left_mem_Ico.mpr r.high
  exact r.rise.injOn (r.clock h₀) (mem_Ici.mpr le_rfl) ((r.section_row h₀).trans r.zero.symm)

theorem tc : ContinuousOn r.time (Ico 0 h) := by
  intro x hx
  apply tendsto_order.mpr
  constructor
  · intro t ht
    rcases lt_or_ge t 0 with hn|hn
    · exact (eventually_mem_nhdsWithin).mono (fun y hy => hn.trans_le (r.clock hy))
    have hr := r.rise hn (r.clock hx) ht
    rw [r.section_row hx] at hr
    filter_upwards [eventually_mem_nhdsWithin,(eventually_gt_nhds hr).filter_mono nhdsWithin_le_nhds] with y hy hu
    exact (r.rise.lt_iff_lt hn (r.clock hy)).mp (hu.trans_eq (r.section_row hy).symm)
  intro t ht
  have hn := (r.clock hx).trans ht.le
  have hr := r.rise (r.clock hx) hn ht
  rw [r.section_row hx] at hr
  filter_upwards [eventually_mem_nhdsWithin,(eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds] with y hy hu
  exact (r.rise.lt_iff_lt (r.clock hy) hn).mp ((r.section_row hy).trans_lt hu)

theorem time_limit : Tendsto r.time (𝓝[Ico 0 h] h) atTop := by
  apply tendsto_atTop.mpr
  intro t
  let s := max t 0
  have hs : 0 ≤ s := le_max_right _ _
  filter_upwards [eventually_mem_nhdsWithin,(eventually_gt_nhds (r.image hs).2).filter_mono nhdsWithin_le_nhds]
    with x hx hu
  exact (le_max_left t 0).trans ((r.rise.lt_iff_lt hs (r.clock hx)).mp (hu.trans_eq (r.section_row hx).symm)).le

theorem time_d (hx : x ∈ Ioo 0 h) :
    HasDerivAt r.time (j*(p.field.eval (r.zt (r.time x))).2)⁻¹ x := by
  have hm : Ico 0 h ∈ 𝓝 x := mem_of_superset (isOpen_Ioo.mem_nhds hx) Ioo_subset_Ico_self
  have ht := r.clock (Ioo_subset_Ico_self hx)
  exact HasDerivAt.of_local_left_inverse (r.tc.continuousAt hm) (r.drow ht) (r.advance _ ht).ne'
    (Filter.Eventually.mono hm (fun _ hy => r.section_row hy))

theorem y (hx : x ∈ Ico 0 h) : (r.zt (r.time x)).2=p.A+x := by
  have he := r.section_row hx
  unfold row at he
  linarith only [he]

theorem high_y (hp : p.saddleRange) (ht : 0 ≤ t) : 0 < (r.zt t).2 :=
  hp.1.trans_le (sub_nonneg.mp (r.image ht).1)

theorem vc (hp : p.saddleRange) (ht : 0 ≤ t) : ContinuousAt r.velocity t :=
  continuousAt_const.mul (((side p).smooth_v (r.high_y hp ht)).continuousAt.comp (r.dz ht).continuousAt)

theorem vlimit (hp : p.saddleRange) : Tendsto r.velocity atTop (𝓝 0) := by
  have he : (side p).v (p.xNull (p.A+h),p.A+h) = 0 := by
    unfold Side.v
    rw [p.xNull_eq]
    simp [chart,Params.t,div_eq_mul_inv]
  have hy := add_pos hp.1 r.high
  have hv := ((side p).smooth_v (z := (p.xNull (p.A+h),p.A+h)) hy).continuousAt.tendsto.comp r.stop
  simpa only [he,mul_zero] using! hv.const_mul j

theorem speed_open (hx : x ∈ Ico 0 h) : r.speed x = r.velocity (r.time x) := ite_eq_right hx.2.ne
theorem speed_stop : r.speed h = 0 := ite_eq_left rfl

theorem sc (hp : p.saddleRange) : ContinuousOn r.speed (Icc 0 h) := by
  intro x hx
  rcases hx.2.lt_or_eq with hl|heq
  · have hm : x ∈ Ico 0 h := ⟨hx.1,hl⟩
    have hu : Ico 0 h ∈ 𝓝[Icc 0 h] x := by
      filter_upwards [eventually_mem_nhdsWithin,(eventually_lt_nhds hl).filter_mono nhdsWithin_le_nhds] with t ht hy
      exact ⟨ht.1,hy⟩
    apply ContinuousWithinAt.mono_of_mem_nhdsWithin _ hu
    exact ((r.vc hp (r.clock hm)).comp_continuousWithinAt (r.tc _ hm)).congr
      (fun t ht => r.speed_open ht) (r.speed_open hm)
  subst x
  have he : Icc 0 h = Ico 0 h ∪ {h} := by
    have hh := r.high
    ext t
    grind
  rw [he,continuousWithinAt_union]
  refine ⟨?_,continuousWithinAt_singleton⟩
  change Tendsto r.speed _ _
  rw [r.speed_stop]
  exact ((r.vlimit hp).comp r.time_limit).congr' (eventually_mem_nhdsWithin.mono (fun t ht => (r.speed_open ht).symm))

end Ray

end

section

open Response Saddle
variable {p : Params}
namespace Ray
variable (r : Ray p h j) {t : ℝ}

theorem weight_eq {y : ℝ} (hy : 0 < y) : (side p).weight y = S p y/y := by
  change (Measure.upper p).weight y=_
  exact Measure.weight rfl hy

theorem move (hp : p.saddleRange) (ht : 0 ≤ t) :
    j*(p.field.eval (r.zt t)).2 = (r.zt t).2^2*r.velocity t/S p (r.zt t).2 := by
  have hy := r.high_y hp ht
  have hS := (S_pos p hy).ne'
  unfold velocity Side.v
  rw [weight_eq hy]
  dsimp [Field.eval,Params.field,Poly.eval,chart,Params.t]
  field_simp
  ring

theorem kick (hp : p.saddleRange) (ht : 0 ≤ t) :
    HasDerivAt r.velocity
      (j*p.h (r.zt t).2*r.velocity t + S p (r.zt t).2/(r.zt t).2*p.R (r.zt t).2) t := by
  have hy := r.high_y hp ht
  have hu := ((side p).ode (r.ode t ht) hy).2
  change HasDerivAt _ ((chart p).damping (r.zt t).2 * (side p).v (r.zt t)
    + (side p).weight (r.zt t).2*(chart p).R (r.zt t).2) _ at hu
  rw [chart_damping p hy hp.2.2.2,chart_R,weight_eq hy] at hu
  refine ((hu.comp t ((hasDerivAt_id' t).const_mul j)).const_mul j).congr_deriv ?_
  unfold velocity
  linear_combination (S p (r.zt t).2/(r.zt t).2*p.R (r.zt t).2)*r.sign

theorem vp (hp : p.saddleRange) (ht : 0 ≤ t) : 0 < r.velocity t := by
  have hh : 0 < j*(p.field.eval (r.zt t)).2 := r.advance t ht
  rw [r.move hp ht,div_pos_iff_of_pos_right (S_pos p (r.high_y hp ht))] at hh
  exact pos_of_mul_pos_right hh (sq_nonneg _)

theorem sp (hp : p.saddleRange) (hx : x ∈ Ico 0 h) : 0 < r.speed x := by
  rw [r.speed_open hx]
  exact r.vp hp (r.clock hx)

theorem sd (hp : p.saddleRange) (hx : x ∈ Ioo 0 h) :
    HasDerivAt r.speed (drag p x*(j-force p x/r.speed x)) x := by
  have hm := Ioo_subset_Ico_self hx
  have hd := (r.kick hp (r.clock hm)).comp x (r.time_d hx)
  have he : r.speed =ᶠ[𝓝 x] r.velocity ∘ r.time := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact r.speed_open (Ioo_subset_Ico_self ht)
  refine (hd.congr_of_eventuallyEq he).congr_deriv ?_
  rw [r.move hp (r.clock hm),r.y hm,←r.speed_open hm]
  have hp' := add_pos hp.1 hx.1
  have hq := (S_pos p hp').ne'
  have hs := (r.sp hp hm).ne'
  have hh : p.A+x-p.A ≠ 0 := (sub_pos.mpr (lt_add_of_pos_right _ hx.1)).ne'
  have hu : 1+(p.A+x) ≠ 0 := (add_pos zero_lt_one hp').ne'
  unfold drag force Saddle.W heightD Params.h
  field_simp
  ring

/-- The clipped endpoint is used only to extend the integrand
continuously to all negative arguments. -/
def damping (t : ℝ) := p.h (r.zt (max 0 t)).2
def clockH (t : ℝ) := ∫ u in 0..t, r.damping u
def factor (c x : ℝ) := c*Real.exp (-j*r.clockH (r.time x))

theorem damping_cont (hp : p.saddleRange) : Continuous r.damping := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hu := le_max_left (0:ℝ) t
  have hv : ContinuousAt (fun s : ℝ => (r.zt (max 0 s)).2) t :=
    (r.dz hu).continuousAt.snd.comp_of_eq (continuousAt_const.max continuousAt_id) rfl
  have hn := (r.high_y hp hu).ne'
  unfold damping Params.h
  fun_prop (disch := assumption)

theorem h_d (hp : p.saddleRange) (ht : 0 ≤ t) :
    HasDerivAt r.clockH (p.h (r.zt t).2) t := by
  have hc := r.damping_cont hp
  refine (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).congr_deriv ?_
  rw [damping,max_eq_right ht]

theorem factor_zero (c : ℝ) : r.factor c 0 = c := by simp [factor,r.time_zero,clockH]

theorem fc (c : ℝ) (hp : p.saddleRange) : ContinuousOn (r.factor c) (Ico 0 h) := by
  intro x hx
  have ht := (r.h_d hp (r.clock hx)).continuousAt.comp_continuousWithinAt (r.tc _ hx)
  exact continuousWithinAt_const.mul ((continuousWithinAt_const.mul ht).rexp)

theorem fd (c : ℝ) (hp : p.saddleRange) (hx : x ∈ Ioo 0 h) :
    HasDerivAt (r.factor c) (-j*drag p x*r.factor c x/r.speed x) x := by
  have hm := Ioo_subset_Ico_self hx
  have hd := (r.h_d hp (r.clock hm)).comp x (r.time_d hx)
  refine (((hd.const_mul (-j)).exp).const_mul c).congr_deriv ?_
  rw [r.move hp (r.clock hm),r.y hm,←r.speed_open hm]
  have hp' := add_pos hp.1 hx.1
  have hq := (S_pos p hp').ne'
  have hs := (r.sp hp hm).ne'
  unfold factor drag heightD Params.h
  simp only [Function.comp_apply]
  field_simp

def leg (hp : p.saddleRange) {c : ℝ} (hc : 0 < c) : Leg (drag p) (force p) h j :=
  ⟨r.speed,r.factor c,r.sc hp,fun _ hx => r.sp hp hx,r.speed_stop,r.fc c hp,
    fun _ _ => mul_pos hc (Real.exp_pos _),fun _ hx => r.sd hp hx,fun _ hx => r.fd c hp hx⟩

def pair (n : Ray p h 1) (s : Ray p h (-1)) (hp : p.saddleRange) {e : ℝ}
    (he : e ∈ Ioo 0 1) : Pair (drag p) (force p) h where
  n := n.leg hp (one_div_pos.mpr (sub_pos.mpr he.2))
  s := s.leg hp (div_pos he.1 (sub_pos.mpr he.2))
  start := by
    change n.factor _ 0 - s.factor _ 0 = _
    rw [n.factor_zero,s.factor_zero,←sub_div,div_self (sub_pos.mpr he.2).ne']

theorem initial (n : Ray p h 1) (s : Ray p h (-1)) (hp : p.saddleRange) {E N e : ℝ}
    (he : e ∈ Ioo 0 1) (hn : n.velocity 0 = Real.sqrt (2*N)) (hs : s.velocity 0 = Real.sqrt (2*E)) :
    Start (pair n s hp he) E N e := by
  refine ⟨?_,?_,n.factor_zero _,s.factor_zero _⟩
  · change n.speed 0=_
    rw [n.speed_open (left_mem_Ico.mpr n.high),n.time_zero,hn]
  change s.speed 0=_
  rw [s.speed_open (left_mem_Ico.mpr s.high),s.time_zero,hs]

end Ray

end

section

open Response Slide Saddle
open ChamberLeft (Sink)
namespace Start
variable {g : Slide.Graph} {x : ℝ} {p : Pair a W h}

theorem weights (v : Start p (g.E x) (g.N x) (ChamberLeft.Pressure.e g x)) :
    p.n.X 0 = ChamberLeft.Pressure.X g x ∧ p.s.X 0 = ChamberLeft.Pressure.Y g x := by
  unfold Leg.X ChamberLeft.Pressure.X ChamberLeft.Pressure.Y ChamberLeft.Pressure.N
    ChamberLeft.Pressure.S ChamberLeft.invspeed
  rw [v.n,v.s,v.up,v.down]
  constructor <;> ring

end Start

def lower (p : Params) := graph (Measure.lower p)

theorem compare {p : Params} (u : Sink p) {m M l : ℝ}
    (v : Active (Measure.lower p) m) (hv : ChamberLeft.read (lower p) m < 1) (hm : m < M)
    (hb : M < p.A) (hr : ∀ x ∈ Icc m M, 0 < p.R (p.A-x))
    {i : Pair (drag p) (force p) l} {o : Pair (drag p) (force p) h}
    (hi : Start i ((lower p).E m) ((lower p).N m) (ChamberLeft.Pressure.e (lower p) m))
    (ho : Start o ((lower p).E M) ((lower p).N M) (ChamberLeft.Pressure.e (lower p) M))
    (hl : 0 < l) (hh : l < h) (hw : Restoring (drag p) (force p) h)
    (hg : ∀ x ∈ Ico 0 l, 0 < i.G x) : Comparison i o := by
  have hs (x : ℝ) (hx : x ∈ Icc m M) : Active (Measure.lower p) x :=
    u.enlarge v hx.1 (hx.2.trans_lt hb) (fun t ht => hr _ ⟨ht.1,ht.2.trans hx.2⟩)
  have hc (x : ℝ) (hx : x ∈ Icc m M) : ChamberLeft.Pressure.Control (lower p) x := by
    let a := hs x hx
    have ha := left_mem_Ico.mpr a.datum.v.pos
    apply ChamberLeft.Pressure.of_row a
    apply ChamberLeft.strengthen (a.datum.v.branches ha)
      (ChamberLeft.bound_closed a.datum (u.active_upward a) ha)
    rw [ChamberLeft.active_value]
    exact u.propagate hx.1 (fun z hz => hs z ⟨hz.1,hz.2.trans hx.2⟩) hv
  obtain ⟨hX,hXY,_⟩ := ChamberLeft.Pressure.strict_order hm (fun t ht => ⟨hs t ht,hc t ht⟩)
  have ha {f : ℝ → ℝ} (hd : ∀ x ∈ Icc m M, 0 < deriv f x) : f m < f M := by
    have ht : StrictMonoOn f (Icc m M) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun x hx => (differentiableAt_of_deriv_ne_zero (hd _ hx).ne').continuousAt.continuousWithinAt)
      exact fun t ht => hd _ (interior_subset ht)
    exact ht (left_mem_Icc.mpr hm.le) (right_mem_Icc.mpr hm.le) hm
  have hn : (lower p).N m < (lower p).N M := ha (fun x hx => (hs x hx).regular.n)
  have he : (lower p).E m < (lower p).E M := ha (fun x hx => (hs x hx).regular.e)
  have hv' := v.datum.v.energy_bounds
  rw [v.index.M_eq] at hv'
  refine ⟨hw,hl,hh,?_,?_,?_,?_,hg⟩
  · rw [hi.n,ho.n]
    exact Real.sqrt_lt_sqrt (mul_pos two_pos hv'.1).le (mul_lt_mul_of_pos_left hn two_pos)
  · rw [hi.s,ho.s]
    exact Real.sqrt_lt_sqrt (mul_pos two_pos (hv'.1.trans hv'.2)).le (mul_lt_mul_of_pos_left he two_pos)
  · rw [ho.weights.1,hi.weights.1]
    exact hX
  rw [ho.weights.1,hi.weights.1,ho.weights.2,hi.weights.2]
  exact hXY

/-- This hypothesis specifies only physical trajectories and their
section data. All speed, pressure and clock relations are conclusions. -/
structure Enclosure (p : Params) (l m : ℝ) where
  h : ℝ
  M : ℝ
  top : l < h
  bottom : m < M
  positive : M < p.A
  high : ∀ y ∈ Ioo p.A (p.A+h), p.R y < 0
  low : ∀ x ∈ Icc m M, 0 < p.R (p.A-x)
  n : Ray p h 1
  s : Ray p h (-1)
  rising : n.velocity 0 = Real.sqrt (2*(lower p).N M)
  falling : s.velocity 0 = Real.sqrt (2*(lower p).E M)

namespace Enclosure
variable {p : Params} {l m : ℝ} (c : Enclosure p l m) (u : Sink p) (v : Active (Measure.lower p) m)

include u v in
theorem other : Active (Measure.lower p) c.M := u.enlarge v c.bottom.le c.positive c.low

include u v in
theorem margin : ChamberLeft.Pressure.e (lower p) c.M ∈ Ioo 0 1 := by
  have hh := (c.other u v).datum.v.duration_pos
  rw [(c.other u v).index.τ_eq] at hh
  exact ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh)⟩

def pair := Ray.pair c.n c.s u.range (c.margin u v)

theorem initial : Start (c.pair u v) ((lower p).E c.M) ((lower p).N c.M) (ChamberLeft.Pressure.e (lower p) c.M) :=
  Ray.initial c.n c.s u.range (c.margin u v) c.rising c.falling

end Enclosure

/-- An actual neutral return and any enclosing physical saddle
passage yield the right-wing ratio test and strict positivity
of the loop weight difference through the inner turn. -/
theorem physical {p : Params} (u : Sink p) {Γ : Orbit} {P : ℝ → ℝ} {r : ℝ}
    (hΓ : Γ ⊆ upperHalfPlane) (hr : ReturnAt p.field Γ P r) (hn : deriv P r = 1) :
    ∃ (L : Loop p.field) (d : TwoArcs p L)
      (v : Active (Measure.lower p) d.low) (w : Active (Measure.upper p) d.high), Set.range L.z = Γ ∧
      ChamberLeft.read (lower p) d.low < 1 ∧
      ∀ c : Enclosure p d.high d.low, (∀ y ∈ Ioo p.A (p.A+c.h), slope p y ≤ 0) →
        let i := Regular.pair w.datum u.range
        let o := c.pair u v
        Comparison i o ∧ 0 < o.G d.high ∧ StrictMonoOn (fun x => o.G x/i.G x) (Ico 0 d.high) := by
  obtain ⟨L,he,d,ht⟩ := flights_of_return u.range hΓ hr
  obtain ⟨w,v,h₁,h₂,h₃⟩ := d.paired_shots u.range
  have hh : (graph (Measure.upper p)).duration d.high = (graph (Measure.lower p)).duration d.low := by
    rw [hn,d.paired_duration u.range,←h₃,←Real.exp_zero] at ht
    exact sub_eq_zero.mp (Real.exp_injective ht.symm)
  have hm : ChamberLeft.read (lower p) d.low < 1 := by
    have hhigh : p.A+d.high=d.y d.b := by unfold TwoArcs.high TwoArcs.hi; ring
    have ha := u.right_value w (by rw [hhigh]; exact d.restoring u.alpha)
    unfold ChamberLeft.read at ha
    rwa [h₁,h₂,hh] at ha
  have ha := Regular.initial w.datum u.range
  unfold Regular.e at ha
  rw [w.index.τ_eq,w.index.M_eq,hh,h₂] at ha
  have hi : Start (Regular.pair w.datum u.range)
      ((lower p).E d.low) ((lower p).N d.low) (ChamberLeft.Pressure.e (lower p) d.low) := by
    rw [show (lower p).E d.low = (graph (Measure.upper p)).E d.high from h₁.symm]
    exact ha
  refine ⟨L,d,v,w,he,hm,fun c hd => ?_⟩
  have hk := compare u v hm c.bottom c.positive c.low hi (c.initial u v) w.pos c.top
    (restoring u c.high hd) (fun _ hx => Regular.positive w.datum u.range hx)
  exact ⟨hk,hk.terminal,hk.ratio⟩

end

section

open Response Slide Saddle
variable {p : Params}
open ChamberLeft (Sink)

/-- An actual upper loop in the quadratic chart, with time zero at
the regular lower turn. The last two entries refer to physical time. -/
structure Homoclinic (p : Params) where
  h : ℝ
  M : ℝ
  top : 0 < h
  bottom : 0 < M
  positive : M < p.A
  saddle : p.R (p.A+h)=0
  z : ℝ → Plane
  ode : ∀ t, HasDerivAt z (p.field.eval (z t)) t
  turn : z 0 = (p.xNull (p.A-M),p.A-M)
  advance : ∀ j t, j^2=1 → 0 < t → 0 < j*(p.field.eval (z (j*t))).2
  stop : ∀ j, j^2=1 → Tendsto (fun t => z (j*t)) atTop (𝓝 (p.xNull (p.A+h),p.A+h))

namespace Homoclinic
variable (c : Homoclinic p) (j : ℝ) (hj : j^2 = 1)

include hj in
theorem has_crossing : ∃ t > (0:ℝ), (c.z (j*t)).2 = p.A := by
  have ht := (continuous_snd.tendsto (p.xNull (p.A+c.h),p.A+c.h)).comp (c.stop j hj)
  have he := ht.eventually (Ioi_mem_nhds (lt_add_of_pos_right p.A c.top))
  obtain ⟨t,ht,hb⟩ := ((eventually_gt_atTop (0:ℝ)).and he).exists
  have hc : Continuous (fun t : ℝ => (c.z (j*t)).2) :=
    (continuous_iff_continuousAt.mpr (fun t => (c.ode t).continuousAt)).snd.comp (continuous_const.mul continuous_id)
  have ha : (c.z (j*0)).2 < p.A := by rw [mul_zero,c.turn]; exact sub_lt_self _ c.bottom
  obtain ⟨x,hx,he⟩ := intermediate_value_Ioo ht.le hc.continuousOn ⟨ha,hb⟩
  exact ⟨x,hx.1,he⟩

def T := (c.has_crossing j hj).choose
theorem time_pos : 0 < c.T j hj := (c.has_crossing j hj).choose_spec.1
theorem crossed : (c.z (j*c.T j hj)).2 = p.A := (c.has_crossing j hj).choose_spec.2

def branch : Ray p c.h j where
  z t := c.z (j*c.T j hj+t)
  sign := hj
  ode t _ := by
    refine ((c.ode _).scomp (j*t) ((hasDerivAt_id' (j*t)).const_add (j*c.T j hj))).congr_deriv ?_
    exact one_smul _ _
  start := by rw [add_zero,c.crossed]
  advance t ht := by
    rw [←mul_add]
    exact c.advance _ _ hj (add_pos_of_pos_of_nonneg (c.time_pos j hj) ht)
  stop := by
    have hT : Tendsto (fun t => c.T j hj+t) atTop atTop := by
      apply tendsto_atTop.mpr
      intro t
      filter_upwards [eventually_ge_atTop t] with y hy
      linarith only [hy,c.time_pos j hj]
    simpa only [Function.comp_def,mul_add] using (c.stop j hj).comp hT

private def mirror (z : Plane) : Plane := (-z.1,z.2)
private theorem mirrored (z : Plane) : (chart p).back.field.eval (mirror z) =
    ((p.field.eval z).1,-(p.field.eval z).2) := by
  apply Prod.ext <;> dsimp [mirror,Perko.Chart.back,chart,Perko.Chart.field,Params.field,
    Field.eval,Poly.eval] <;> ring

/-- Shots use the repository's reflected chart and time convention. -/
def shot : sideShot (Measure.lower p) (-j) c.M where
  z t := mirror (c.z (j*t))
  d := c.T j hj
  pos := c.time_pos j hj
  ode t _ := by
    have hd := (c.ode (j*t)).scomp t ((hasDerivAt_id' t).const_mul j)
    have ha : HasDerivAt (fun t => (c.z (j*t)).1) ((j*1)*(p.field.eval (c.z (j*t))).1) t := hd.fst
    have hb : HasDerivAt (fun t => (c.z (j*t)).2) ((j*1)*(p.field.eval (c.z (j*t))).2) t := hd.snd
    refine (ha.neg.prodMk hb).congr_deriv ?_
    rw [orient_eval (by rwa [neg_sq]),mirrored]
    apply Prod.ext <;> dsimp <;> ring
  start := by
    rw [mul_zero,c.turn]
    have hs : (Measure.lower p).y c.M=p.A-c.M := by change p.A+(-1)*c.M=_; ring
    rw [hs,p.xNull_eq]
    simp [mirror,Slide.turn,chart,Perko.Chart.back,Params.t,div_eq_mul_inv]
  endrow := c.crossed j hj
  forward t ht := by
    rw [orient_eval (by rwa [neg_sq]),mirrored]
    change 0 < (p.A-(p.A+(-1)*c.M))*(-j*(-(p.field.eval (c.z (j*t))).2))
    have ha := c.advance j t hj ht.1
    linarith only [mul_pos c.bottom ha]

theorem energy (hp : p.saddleRange) :
    (c.branch j hj).velocity 0 = Real.sqrt (2*Slide.energy (Measure.lower p) (-j) c.M) := by
  let s := c.shot j hj
  let r := c.branch j hj
  have he : Slide.velocity (Measure.lower p) (-j) c.M = -(Ray.side p).v (r.zt 0) := by
    rw [sideShot.velocity_eq s]
    change (Measure.lower p).v (mirror (c.z (j*c.T j hj))) = -(Ray.side p).v (c.z (j*c.T j hj+j*0))
    rw [mul_zero,add_zero]
    dsimp [Side.v,Side.weight,Ray.side,Measure.lower,lowerSide,upperSide,Perko.Chart.back,mirror]
    ring
  have ha : 2*Slide.energy (Measure.lower p) (-j) c.M = (r.velocity 0)^2 := by
    unfold Slide.energy Ray.velocity
    rw [he,mul_pow,hj,one_mul,neg_sq]
    ring
  rw [ha,Real.sqrt_sq (r.vp hp le_rfl).le]

def enclosure (hp : p.saddleRange) {l m : ℝ} (hl : l < c.h) (hm : m < c.M)
    (hh : ∀ y ∈ Ioo p.A (p.A+c.h), p.R y < 0) (hr : ∀ x ∈ Icc m c.M, 0 < p.R (p.A-x)) :
    Enclosure p l m where
  h := c.h
  M := c.M
  top := hl
  bottom := hm
  positive := c.positive
  high := hh
  low := hr
  n := c.branch 1 (by norm_num)
  s := c.branch (-1) (by norm_num)
  rising := c.energy 1 (by norm_num) hp
  falling := c.energy (-1) (by norm_num) hp

end Homoclinic

end

section

open Saddle
namespace Positive
variable {p : Params} (u : p.admissible) {y : ℝ}
include u

theorem sink : ChamberLeft.Sink p := by
  obtain ⟨ha,⟨hq,hq',_,hθ⟩,hα,hβ,_⟩ := u
  exact ⟨ha,by linarith,by linarith,hq.ne',hθ.le,hα,(hθ.trans hβ).le⟩

theorem angle : 4 < p.A + 2*(1+p.A)*p.q := by
  have hs := u.2.2.2.2.1
  unfold Params.pStar Params.p Params.k at hs
  rw [lt_div_iff₀ (add_pos zero_lt_one u.1)] at hs
  linarith only [hs]

theorem large : 2 < p.A := by
  linarith only [angle u,mul_lt_mul_of_pos_left u.2.1.2.1 (add_pos zero_lt_one u.1)]

/-- A polynomial bound for the smooth part of the force slope. -/
theorem smooth (hy : p.A < y) :
    p.β*y^2*(p.k-p.q*y) ≤ p.k*p.θ*((p.A-1)*y+p.A)*(1+y)^2 := by
  have ha := large u
  have hq := u.2.1.1
  have hp := u.1
  have hp' := u.1.trans hy
  have hk := (sink u).kpos
  have hθ := u.2.1.2.2.2
  have hβ := hθ.trans u.2.2.2.1
  have hA : 0 < p.A-1 := by linarith
  have hw : 0 < ((p.A-1)*y+p.A)*(1+y)^2 := by positivity
  rcases le_or_gt (p.k-p.q*y) 0 with hn|hn
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn).trans (by positivity)
  have hz := sub_pos.mpr hy
  have hd : 0 < p.k-p.q*p.A := by linarith only [hn,mul_lt_mul_of_pos_left hy hq]
  have hu : 0 < p.A^2-2*p.A-1+p.q*(p.A+1)*(2*p.A+1) := by
    linarith only [hp,mul_lt_mul_of_pos_right (angle u) (show 0 < 2*p.A+1 by positivity)]
  have ht : 0 < 2*p.A^2-2*p.A-3 := by nlinarith only [ha]
  have hv : 0 < (p.k-p.q*p.A)*((p.A-1)*y+p.A)*(1+y)^2-
      (1+p.A)^2*y^2*(p.k-p.q*y) := by
    rw [show (p.k-p.q*p.A)*((p.A-1)*y+p.A)*(1+y)^2-(1+p.A)^2*y^2*(p.k-p.q*y) =
      (y-p.A)*(1+p.A)*(p.A^2-2*p.A-1+p.q*(p.A+1)*(2*p.A+1)) +
      (y-p.A)^2*((p.k-p.q*p.A)*(2*p.A^2-2*p.A-3)+2*p.q*p.A*(1+p.A)^2) +
      (y-p.A)^3*((p.k-p.q*p.A)*(p.A-1)+p.q*(1+p.A)^2) by unfold Params.k; ring]
    positivity
  have he : p.f p.p = (p.k-p.q*p.A)/(p.k*(1+p.A)^2) := by
    unfold Params.f Params.p
    field_simp
    unfold Params.k
    ring
  have hb := u.2.2.2.2.2
  rw [he,div_lt_div_iff₀ (by positivity) hβ] at hb
  apply le_of_mul_le_mul_left _ (show 0 < (1+p.A)^2 by positivity)
  linarith only [mul_pos hβ hv,mul_lt_mul_of_pos_right hb hw]

/-- This estimate needs no lower bound on beta/theta beyond
admissibility, and stays strict at every finite right height. -/
theorem slope_bound (hy : p.A < y) : slope p y < -p.k*p.C := by
  have hk := (sink u).kpos
  have hα := (sink u).alpha
  have hA := u.1
  have hq := u.2.1.1
  have hh := sub_pos.mpr hy
  have hp := hA.trans hy
  have hs := S_pos p hp
  have hθ : p.γ = p.k*(p.θ-p.C) := by rw [theta_eq]; field_simp; ring
  have he : -p.k*p.C - slope p y =
      (p.k*p.θ*((p.A-1)*y+p.A)*(1+y)^2-p.β*y^2*(p.k-p.q*y))/((y-p.A)*(1+y)^3) +
      p.α*y^2*(p.k*p.A+p.q*y)/((y-p.A)^3*(1+y)) := by
    unfold Saddle.slope regularD Sd Jd poleD heightD
    rw [hθ]
    field_simp
    ring
  apply sub_pos.mp
  rw [he]
  have hb := sub_nonneg.mpr (smooth u hy)
  positivity

theorem chord (hc : 0 < p.C) {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    (z-x)*p.R y < (y-x)*p.R z + (z-y)*p.R x := by
  have hk := large u
  have hA : 0 < p.A-1 := by linarith
  have hp := u.1
  have hq := u.2.1.1
  have ht : 0 < p.t := by unfold Params.t; positivity
  have hy := hx.trans hxy
  have hz := hy.trans hyz
  have h₁ := sub_pos.mpr hxy
  have h₂ := sub_pos.mpr hyz
  have h₃ := sub_pos.mpr (hxy.trans hyz)
  have he : (y-x)*p.R z + (z-y)*p.R x - (z-x)*p.R y =
      (y-x)*(z-y)*(z-x)*(p.C + (p.A-1)*p.A*p.t/(x*y*z) +
        p.q*p.A^2*p.t^2*(x*y+y*z+z*x)/(x*y*z)^2) := by
    rw [p.R_expand hx.ne',p.R_expand hy.ne',p.R_expand hz.ne']
    field_simp
    ring
  apply sub_pos.mp
  rw [he]
  positivity

theorem high (hc : 0 < p.C) (he : p.R (p.A+h)=0) (hy : y ∈ Ioo p.A (p.A+h)) : p.R y < 0 := by
  have hd := chord u hc u.1 hy.1 hy.2
  rw [he,mul_zero,zero_add] at hd
  exact neg_of_mul_neg_right (hd.trans (mul_neg_of_pos_of_neg (sub_pos.mpr hy.2) (sink u).rneg))
    (sub_nonneg.mpr (hy.1.trans hy.2).le)

theorem low (hc : 0 < p.C) {m M : ℝ} (hm : 0 < m) (hM : M < p.A)
    (he : 0 < p.R (p.A-m)) (hx : x ∈ Icc m M) : 0 < p.R (p.A-x) := by
  rcases hx.1.eq_or_lt with rfl|hv
  · exact he
  have hy := sub_lt_sub_left hv p.A
  have hz := sub_lt_self p.A hm
  have hd := chord u hc (sub_pos.mpr (hx.2.trans_lt hM)) hy hz
  have hp := mul_pos (sub_pos.mpr (hy.trans hz)) he
  have hn := mul_neg_of_pos_of_neg (sub_pos.mpr hy) (sink u).rneg
  exact pos_of_mul_pos_right (by linarith only [hp,hn,hd]) (sub_nonneg.mpr hz.le)

end Positive

end

section

open Saddle
variable {p : Params}
namespace Ray

variable (r : Ray p h j)

theorem grows (hp : p.saddleRange) : Tendsto r.clockH atTop atTop := by
  have hA := hp.1
  have hh := r.high
  let y := p.A+h
  have hy : 0 < y := add_pos hA hh
  have hh' : 0 < p.h y := by
    have h₁ : 0 < y-p.A := by dsimp [y]; linarith
    unfold Params.h
    positivity
  have hc : ContinuousAt p.h y := by
    have hn := hy.ne'
    unfold Params.h
    fun_prop (disch := assumption)
  have ht : Tendsto (fun t => p.h (r.zt t).2) atTop (𝓝 (p.h y)) :=
    hc.tendsto.comp ((continuous_snd.tendsto (p.xNull y,y)).comp r.stop)
  let d := p.h y/2
  have hd : 0 < d := half_pos hh'
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((eventually_ge_atTop (0:ℝ)).and
    (ht.eventually (Ioi_mem_nhds (half_lt_self hh'))))
  let f := fun s => r.clockH s-d*s
  have hs (t : ℝ) (hu : T ≤ t) : HasDerivAt f (p.h (r.zt t).2-d) t := by
    simpa only [mul_one] using! (r.h_d hp (hT t hu).1).sub ((hasDerivAt_id' t).const_mul d)
  have hm : StrictMonoOn f (Ici T) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (fun t hu => (hs _ hu).continuousAt.continuousWithinAt)
    intro t hu
    rw [(hs t (interior_subset hu)).deriv]
    exact sub_pos.mpr (hT _ (interior_subset hu)).2
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop ((b-f T)/d)] with t ht hn
  have hv := hm.monotoneOn (mem_Ici.mpr le_rfl) ht ht
  have hz := (div_le_iff₀ hd).mp hn
  dsimp [f] at hv hz
  linarith only [hv,hz]

theorem negative_near (n : Ray p h 1) (s : Ray p h (-1)) (hp : p.saddleRange)
    {e : ℝ} (he : e ∈ Ioo 0 1) : ∃ x ∈ Ico 0 h, (pair n s hp he).G x < 0 := by
  have hr : (𝓝[Ico 0 h] h).NeBot := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [closure_Ico n.high.ne]
    exact right_mem_Icc.mpr n.high.le
  let q := pair n s hp he
  have hm := (n.grows hp).comp n.time_limit
  have hu := (s.grows hp).comp s.time_limit
  have hf : ∀ᶠ x in 𝓝[Ico 0 h] h, x ∈ Ico 0 h ∧ q.G x < 0 := by
    filter_upwards [eventually_mem_nhdsWithin,hm.eventually (eventually_gt_atTop (0:ℝ)),
      hu.eventually (eventually_gt_atTop (Real.log (1/e)))] with x hx h₁ h₂
    change 0 < n.clockH (n.time x) at h₁
    change Real.log (1/e) < s.clockH (s.time x) at h₂
    have hv := Real.exp_lt_exp.mpr h₂
    rw [Real.exp_log (one_div_pos.mpr he.1)] at hv
    have ha := sub_pos.mpr he.2
    have h₃ := Real.exp_lt_one_iff.mpr (neg_neg_of_pos h₁)
    have h₄ := (div_lt_iff₀ he.1).mp hv
    refine ⟨hx,sub_neg.mpr ?_⟩
    change 1/(1-e)*Real.exp (-1*n.clockH (n.time x)) <
      e/(1-e)*Real.exp (-(-1)*s.clockH (s.time x))
    rw [neg_one_mul,neg_neg,one_mul,div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_div_iff_of_pos_right ha]
    linarith only [h₃,h₄]
  exact hf.exists

end Ray

def Switch (G : ℝ → ℝ) (l h : ℝ) := ∃ y ∈ Ioo l h, G y=0 ∧
    (∀ x ∈ Ico 0 y, 0 < G x) ∧ ∀ x ∈ Ioo y h, G x < 0

theorem Comparison.switch {l : ℝ} {i : Pair a W l} {o : Pair a W h}
    (H : Comparison i o) (hn : ∃ x ∈ Ico 0 h, o.G x < 0) : Switch o.G l h := by
  obtain ⟨x,hx,hn⟩ := hn
  have hm := o.Gfall H.force
  have hl : l ∈ Ico 0 h := ⟨H.lo.le,H.lt⟩
  have hv : l < x := (hm.lt_iff_gt hx hl).mp (hn.trans H.terminal)
  have hs : Icc l x ⊆ Ico 0 h := fun _ hu => ⟨H.lo.le.trans hu.1,hu.2.trans_lt hx.2⟩
  obtain ⟨y,hy,he⟩ := intermediate_value_Ioo' hv.le (o.Gc.mono hs) ⟨hn,H.terminal⟩
  have hu := hs (Ioo_subset_Icc_self hy)
  refine ⟨y,⟨hy.1,hu.2⟩,he,fun t ht => ?_,fun t ht => ?_⟩
  · exact he.symm.trans_lt (hm ⟨ht.1,ht.2.trans hu.2⟩ hu ht.2)
  exact (hm hu ⟨hu.1.trans ht.1.le,ht.2⟩ ht.1).trans_eq he

end

section

open Response Slide Saddle
open ChamberLeft (Sink)
namespace Interior
variable {c : Perko.Chart} (s : Side c) (h : ℝ)

def n (x : ℝ) := ChamberLeft.Pressure.N (graph (move s x)) (h-x)
def v (x : ℝ) := ChamberLeft.Pressure.S (graph (move s x)) (h-x)
def e (x : ℝ) := ChamberLeft.Pressure.e (graph (move s x)) (h-x)
def pressure (x : ℝ) := ChamberLeft.Pressure.X (graph (move s x)) (h-x) +
  ChamberLeft.Pressure.Y (graph (move s x)) (h-x)
def J (x : ℝ) := -Slide.integral (move s x) s.e (h-x) + (1+2*c.q)*Real.log (s.y x)
def G (x : ℝ) := Real.exp (J s h x-J s h 0)*(1-e s h x)/(1-e s h 0)

variable {s h} (w : Active s h)
include w

theorem margin (hx : x ∈ Ico 0 h) : 0 < 1-e s h x :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (w.cut hx).pos_time))

theorem positive (hx : x ∈ Ico 0 h) : 0 < G s h x :=
  div_pos (mul_pos (Real.exp_pos _) (margin w hx)) (margin w (left_mem_Ico.mpr w.pos))

theorem normal : G s h 0=1 := by
  rw [G,sub_self,Real.exp_zero,one_mul,div_self (margin w (left_mem_Ico.mpr w.pos)).ne']

theorem start : HasDerivAt (e s h) (e s h 0*s.a 0*(v s h 0+n s h 0)) 0 ∧
    HasDerivAt (J s h) (-s.a 0*n s h 0) 0 := by
  let p := w.shots.some
  have ht := (p.moving w.toReturning w.unit).2.2
  have hn := (p.speeds w.toReturning w.unit).2
  have hk := (moving_speed p.ret w.toReturning s.unit).2.2
  have hy : HasDerivAt s.y s.e 0 := by
    simpa only [mul_one] using! ((hasDerivAt_id' 0).const_mul s.e).const_add s.m
  have hz : s.y 0=s.m := by simp [Side.y]
  constructor
  · refine ht.neg.exp.congr_deriv ?_
    unfold e v n ChamberLeft.Pressure.e ChamberLeft.Pressure.N ChamberLeft.Pressure.S ChamberLeft.invspeed
    simp only [sub_zero,move_zero,Slide.speed,Pi.neg_apply]
    ring
  refine (hk.neg.add ((hy.log (by rw [hz]; exact w.positive.ne')).const_mul (1+2*c.q))).congr_deriv ?_
  have he : Slide.velocity s s.e h= -Slide.speed ((graph s).N h) := by linarith only [hn]
  rw [he,hz]
  unfold n ChamberLeft.Pressure.N ChamberLeft.invspeed
  simp only [sub_zero,move_zero,Slide.speed,div_neg]
  ring

theorem moving (hx : x ∈ Ico 0 h) :
    HasDerivAt (e s h) (e s h x*s.a x*(v s h x+n s h x)) x ∧
    HasDerivAt (J s h) (-s.a x*n s h x) x := by
  obtain ⟨he,hj⟩ := start (w.cut hx)
  have hv : v (move s x) (h-x) 0 = v s h x := by simp [v]
  have hn : n (move s x) (h-x) 0 = n s h x := by simp [n]
  have hw : e (move s x) (h-x) 0 = e s h x := by simp [e]
  rw [moved_a,zero_add,hn,hw,hv] at he
  rw [moved_a,zero_add,hn] at hj
  let q := fun y => y-x
  have hd : HasDerivAt q 1 x := (hasDerivAt_id' x).sub_const x
  have hz : 0=q x := (sub_self _).symm
  rw [hz] at he hj
  have hf : e (move s x) (h-x) ∘ q = e s h := by
    funext y
    simp only [e,Function.comp_apply,q,move_move,show x+(y-x)=y by ring,show h-x-(y-x)=h-y by ring]
  have hg : J (move s x) (h-x) ∘ q = J s h := by
    funext y
    simp only [J,Function.comp_apply,q,move_move,show x+(y-x)=y by ring,show h-x-(y-x)=h-y by ring,
      moved_y,sub_add_cancel,show (move s x).e=s.e from rfl]
  constructor
  · simpa only [mul_one,hf] using he.comp x hd
  simpa only [mul_one,hg] using hj.comp x hd

theorem derivG (hx : x ∈ Ico 0 h) : HasDerivAt (G s h) (-s.a x*G s h x*pressure s h x) x := by
  obtain ⟨he,hj⟩ := moving w hx
  refine ((((hj.sub_const (J s h 0)).exp.mul (he.const_sub 1)).div_const (1-e s h 0))).congr_deriv ?_
  have hp := (margin w hx).ne'
  have h₀ := (margin w (left_mem_Ico.mpr w.pos)).ne'
  have hv : pressure s h x = n s h x/(1-e s h x) + e s h x*v s h x/(1-e s h x) := rfl
  rw [hv,G]
  field_simp
  ring

theorem ratio {l : ℝ} (u : Active s l) (hl : l < h)
    (hp : ∀ x ∈ Ico 0 l, pressure s h x < pressure s l x) :
    StrictMonoOn (fun x => G s h x/G s l x) (Ico 0 l) := by
  have hd (x : ℝ) (hx : x ∈ Ico 0 l) : HasDerivAt (fun t => G s h t/G s l t)
      (s.a x*(G s h x/G s l x)*(pressure s l x-pressure s h x)) x := by
    have hg := (positive u hx).ne'
    refine ((derivG w ((Ico_subset_Ico_right hl.le) hx)).fun_div (derivG u hx) hg).congr_deriv ?_
    field_simp
    ring
  apply strictMonoOn_of_deriv_pos (convex_Ico _ _) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
  rw [interior_Ico]
  intro t ht
  have hm := Ioo_subset_Ico_self ht
  rw [(hd t hm).deriv]
  exact mul_pos (mul_pos (u.damping _ (Ioo_subset_Ioc_self ht)) (div_pos
    (positive w ((Ico_subset_Ico_right hl.le) hm)) (positive u hm))) (sub_pos.mpr (hp t hm))

end Interior

end

section

open Response Slide Saddle
open ChamberLeft (Sink)

theorem Interior.increasing {p : Params} (h : Sink p) {L : Loop p.field} (d : TwoArcs p L)
    (u : Active (Measure.lower p) d.low) (hm : ChamberLeft.read (lower p) d.low < 1)
    {b : ℝ} (hab : d.low < b) (hb : b < p.A) (hR : ∀ x ∈ Icc d.low b, 0 < p.R (p.A-x)) :
    StrictMonoOn (fun x => G (Measure.lower p) b x/G (Measure.lower p) d.low x) (Ico 0 d.low) := by
  have hlow : p.A-d.low=d.y d.a := by unfold TwoArcs.low TwoArcs.lo; ring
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
  apply Interior.ratio (ha b ⟨hab.le,le_rfl⟩) u hab
  intro x hx
  have hu (t : ℝ) (ht : t ∈ Icc (d.low-x) (b-x)) : Active (move (Measure.lower p) x) t ∧
      ChamberLeft.Pressure.Control (graph (move (Measure.lower p) x)) t := by
    have h₁ : d.low ≤ t+x := by linarith only [ht.1]
    have h₂ : t+x ≤ b := by linarith only [ht.2]
    let w := ha (t+x) ⟨h₁,h₂⟩
    have hv := h.propagate h₁ (fun y hy => ha y ⟨hy.1,hy.2.trans h₂⟩) hm
    have hi : x ∈ Ico 0 (t+x) := ⟨hx.1,hx.2.trans_le h₁⟩
    have hz := h.controls w hv (fun y z hy hyz hz => hs y z hy hyz (hz.trans_le h₂)) hi
    simpa only [add_sub_cancel_right] using! And.intro (w.cut hi) hz
  exact (ChamberLeft.Pressure.strict_order (sub_lt_sub_right hab x) hu).2.2

def Wings {p : Params} {l h : ℝ} (m M : ℝ) (i : Pair (drag p) (force p) l) (o : Pair (drag p) (force p) h) : Prop :=
  StrictMonoOn (fun x => Interior.G (Measure.lower p) M x/Interior.G (Measure.lower p) m x) (Ico 0 m) ∧
  StrictMonoOn (fun x => o.G x/i.G x) (Ico 0 l) ∧ Switch o.G l h

/-- The loop is specified by one trajectory, the two extremal
ordinates and the signs of its vertical velocities. -/
theorem both {p : Params} (u : Sink p) {Γ : Orbit} {P : ℝ → ℝ} {r : ℝ}
    (hΓ : Γ ⊆ upperHalfPlane) (hr : ReturnAt p.field Γ P r) (hn : deriv P r = 1) :
    ∃ (L : Loop p.field) (d : TwoArcs p L) (w : Active (Measure.upper p) d.high), Set.range L.z = Γ ∧
      ∀ c : Homoclinic p, d.high < c.h → d.low < c.M →
        (∀ y ∈ Ioo p.A (p.A+c.h), p.R y < 0) → (∀ x ∈ Icc d.low c.M, 0 < p.R (p.A-x)) →
        (∀ y ∈ Ioo p.A (p.A+c.h), slope p y ≤ 0) →
        ∃ he : ChamberLeft.Pressure.e (lower p) c.M ∈ Ioo 0 1,
          Wings d.low c.M (Regular.pair w.datum u.range)
            (Ray.pair (c.branch 1 (by norm_num)) (c.branch (-1) (by norm_num)) u.range he) := by
  obtain ⟨L,d,v,w,hi,hm,hg⟩ := physical u hΓ hr hn
  refine ⟨L,d,w,hi,fun c hl hd hR hM hs => ?_⟩
  let g := c.enclosure u.range hl hd hR hM
  obtain ⟨hP,_,hQ⟩ := hg g hs
  have hst := hP.switch (Ray.negative_near g.n g.s u.range (g.margin u v))
  exact ⟨g.margin u v,Interior.increasing u d v hm hd c.positive hM,hQ,hst⟩

/-- No separate force or clock hypotheses in the positive-q,
positive-C strict sink range. -/
theorem Positive.physical {p : Params} (u : p.admissible) (hC : 0 < p.C)
    {Γ : Orbit} {P : ℝ → ℝ} {r : ℝ} (hr : ReturnAt p.field Γ P r) (hn : deriv P r = 1)
    (c : Homoclinic p) (hc : ∀ z ∈ Γ, z.2 ∈ Ioo (p.A-c.M) (p.A+c.h)) :
    ∃ (L : Loop p.field) (d : TwoArcs p L) (w : Active (Measure.upper p) d.high)
      (he : ChamberLeft.Pressure.e (lower p) c.M ∈ Ioo 0 1), Set.range L.z = Γ ∧
      Wings d.low c.M (Regular.pair w.datum (sink u).range)
        (Ray.pair (c.branch 1 (by norm_num)) (c.branch (-1) (by norm_num)) (sink u).range he) := by
  have hΓ : Γ ⊆ upperHalfPlane := fun z hz => (sub_pos.mpr c.positive).trans (hc z hz).1
  obtain ⟨L,d,w,he,hg⟩ := both (sink u) hΓ hr hn
  have hlow : p.A-d.low=d.y d.a := by unfold TwoArcs.low TwoArcs.lo; ring
  have hhigh : p.A+d.high=d.y d.b := by unfold TwoArcs.high TwoArcs.hi; ring
  have hs (t : ℝ) : d.y t ∈ Ioo (p.A-c.M) (p.A+c.h) := hc _ (he ▸ mem_range_self t)
  have hm : d.low < c.M := by linarith only [hlow,(hs d.a).1]
  have hl : d.high < c.h := by linarith only [hhigh,(hs d.b).2]
  have hh : 0 < p.R (p.A-d.low) := by rw [hlow]; exact d.bottom
  obtain ⟨hv,hw⟩ := hg c hl hm (fun _ hy => high u hC c.saddle hy)
    (fun _ hx => low u hC d.lower_return.pos c.positive hh hx)
    (fun _ hy => (slope_bound u hy.1).le.trans (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sink u).kpos.le) hC.le))
  exact ⟨L,d,w,hv,he,hw⟩

end

end ChamberRight
