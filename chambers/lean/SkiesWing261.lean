import SkiesSwitch261
import FourCycles.Visits

/-! Folding a periodic orbit on its attained projection. All sign and
monotonicity tests below are local to this projection. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies
open FourCycles FourCycles.Perko.Chart FourCycles.Response
open DoubleParams (Pullback)
variable {c : Perko.Chart} {L : Loop c.field}

structure Scheme (r : Visits L) where
  m : ℝ
  middle : m ∈ Ioo r.l r.h
  neg : ∀ x ∈ Ico r.l m, c.damping x < 0
  pos : ∀ x ∈ Ioc m r.h, 0 < c.damping x

def force (c : Perko.Chart) (x : ℝ) := -Real.exp (-c.q*Real.log x)*c.R x/c.damping x
def speed (c : Perko.Chart) (x : ℝ) := Real.exp (-c.q*Real.log x)/x
def D (c : Perko.Chart) (x : ℝ) := c.damping x * speed c x

theorem speed_pos {x : ℝ} (hx : 0 < x) : 0 < speed c x := div_pos (Real.exp_pos _) hx

theorem force_cont {x : ℝ} (hx : 0 < x) (hd : c.damping x≠0) : ContinuousAt (force c) x := by
  have hf : ContinuousAt c.damping x := by unfold damping;fun_prop (disch:=exact hx.ne')
  have hg : ContinuousAt c.R x := by unfold R Poly.eval;fun_prop (disch:=exact hx.ne')
  unfold force
  fun_prop (disch:=first | assumption | exact hx.ne')

namespace Scheme
variable {r : Visits L} (s : Scheme r) {x : ℝ}

def H (x : ℝ) := ∫ v in s.m..x, D c (max r.l v)
theorem dh (hx : r.l ≤ x) : HasDerivAt s.H (D c x) x := by
  have hc : Continuous (fun v => D c (max r.l v)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hp : 0 < max r.l x := lt_max_of_lt_left r.low
    unfold D speed damping
    fun_prop (disch:=exact hp.ne')
  have hd := (hc.integral_hasStrictDerivAt s.m x).hasDerivAt
  rw [max_eq_right hx] at hd
  exact hd

theorem Kn : s.H s.m = 0 := by simp [H]
theorem DN (hx : x ∈ Icc r.l r.h) (hn : x ≠ s.m) : c.damping x ≠ 0 := by
  rcases hn.lt_or_gt with ht|ht
  · exact (s.neg _ ⟨hx.1,ht⟩).ne
  exact (s.pos _ ⟨ht,hx.2⟩).ne'

theorem low : StrictAntiOn s.H (Icc r.l s.m) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun _ hx => (s.dh hx.1).continuousAt.continuousWithinAt)
  intro x hx
  rw [interior_Icc] at hx
  rw [(s.dh hx.1.le).deriv]
  exact mul_neg_of_neg_of_pos (s.neg _ ⟨hx.1.le,hx.2⟩) (speed_pos (r.low.trans hx.1))

theorem high : StrictMonoOn s.H (Icc s.m r.h) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun _ hx => (s.dh (s.middle.1.le.trans hx.1)).continuousAt.continuousWithinAt)
  intro x hx
  rw [interior_Icc] at hx
  have hl := s.middle.1.trans hx.1
  rw [(s.dh hl.le).deriv]
  exact mul_pos (s.pos _ ⟨hx.1,hx.2.le⟩) (speed_pos (r.low.trans hl))

structure Wing where
  X : ℝ → ℝ
  top : ℝ
  hp : 0 < top
  start : X 0=s.m
  stop : X top=r.l ∨ X top=r.h
  cont : ContinuousOn X (Icc 0 top)
  mid : MapsTo X (Ioo 0 top) (Ioo r.l r.h)
  all : MapsTo X (Icc 0 top) (Icc r.l r.h)
  inv : ∀ x ∈ Icc 0 top, s.H (X x)=x

theorem inner : ∃ i : s.Wing, i.X i.top=r.l ∧ ∀ x ∈ Icc 0 i.top, i.X x ≤ s.m := by
  have ha := s.middle.1.le
  have hl := left_mem_Icc.mpr ha
  have hm := right_mem_Icc.mpr ha
  have hp := s.low hl hm s.middle.1
  rw [s.Kn] at hp
  obtain ⟨v⟩ := Pullback.of_anti ha (fun _ hx => (s.dh hx.1).continuousAt.continuousWithinAt) s.low rfl s.Kn
  have he := v.left _ hm
  rw [s.Kn] at he
  refine ⟨⟨v.x,_,hp,he,.inl (v.left _ hl),v.cont,?_,?_,v.right⟩,v.left _ hl,fun x hx => (v.closed hx).2⟩
  · exact fun _ hx => ⟨(v.interior hx).1,(v.interior hx).2.trans s.middle.2⟩
  exact fun _ hx => ⟨(v.closed hx).1,(v.closed hx).2.trans s.middle.2.le⟩

theorem outer : ∃ e : s.Wing, e.X e.top=r.h ∧ ∀ x ∈ Icc 0 e.top, s.m ≤ e.X x := by
  have ha := s.middle.2.le
  have hh := right_mem_Icc.mpr ha
  have hm := left_mem_Icc.mpr ha
  have hp := s.high hm hh s.middle.2
  rw [s.Kn] at hp
  obtain ⟨v⟩ := Pullback.of_mono ha (fun _ hx =>
    (s.dh (s.middle.1.le.trans hx.1)).continuousAt.continuousWithinAt) s.high s.Kn rfl
  have he := v.left _ hm
  rw [s.Kn] at he
  refine ⟨⟨v.x,_,hp,he,.inr (v.left _ hh),v.cont,?_,?_,v.right⟩,v.left _ hh,fun x hx => (v.closed hx).1⟩
  · exact fun _ hx => ⟨s.middle.1.trans (v.interior hx).1,(v.interior hx).2⟩
  exact fun _ hx => ⟨s.middle.1.le.trans (v.closed hx).1,(v.closed hx).2⟩

namespace Wing
variable {s : Scheme r} (v : s.Wing)
theorem off (hx : x ∈ Ioc 0 v.top) : v.X x ≠ s.m := by
  intro he
  have hi := v.inv x ⟨hx.1.le,hx.2⟩
  rw [he,s.Kn] at hi
  exact hx.1.ne hi

theorem dx (hx : x ∈ Ioo 0 v.top) : HasDerivAt v.X (D c (v.X x))⁻¹ x := by
  have hm := Icc_mem_nhds hx.1 hx.2
  have hp := v.all (Ioo_subset_Icc_self hx)
  have hn := s.DN hp (v.off ⟨hx.1,hx.2.le⟩)
  exact HasDerivAt.of_local_left_inverse (v.cont.continuousAt hm) (s.dh hp.1)
    (mul_ne_zero hn (speed_pos (r.low.trans_le hp.1)).ne') (by filter_upwards [hm] with t ht; exact v.inv _ ht)

end Wing
end Scheme
end Chambers.Skies
