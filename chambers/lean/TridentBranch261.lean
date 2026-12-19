/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- The invariant saddle edge cannot close above a mark with nonpositive trace. -/
import TridentTerminal261
import FourCycles.DoubleGraph
open Set TridentTerminal
noncomputable section
namespace TridentBranch
structure Profile where
  a : ℝ
  B : ℝ
  C : ℝ
  m : ℝ
  M : ℝ
  N : ℝ
  ap : 0<a
  bp : 0<B
  cp : 0<C
  mp : 0<m
  mark : m≤M

variable {l n u v h k x y : ℝ}

namespace Profile
variable (s : Profile)
def density (x : ℝ) := x^s.a
def potential (x : ℝ) := s.B*s.density x*(x/(s.a+1)-s.M/s.a)
def force (x : ℝ) := -s.C/s.B*s.density x*((x-s.m)*(x-s.N))/(x-s.M)
def offset := s.C/s.B*(s.m+s.N-s.M-(s.a+1)*s.M/s.a)
def pole := s.C/s.B*((s.M-s.m)*(s.N-s.M))
def ratio (l n : ℝ) := s.density l/s.density n
def secant (l n : ℝ) := (1/(n-s.M)+s.ratio l n/(s.M-l))/(1-s.ratio l n)

theorem mp' : 0 < s.M := s.mp.trans_le s.mark
theorem pole_pos (hn:s.M<s.N) : 0 ≤ s.pole :=
  mul_nonneg (div_nonneg s.cp.le s.bp.le) (mul_nonneg (sub_nonneg.mpr s.mark) (sub_nonneg.mpr hn.le))

theorem decomposition (hx : x ≠ s.M) :
    s.force x = -(s.a+1)*s.C/s.B^2*s.potential x+s.density x*(s.offset+s.pole/(x-s.M)) := by
  have := s.ap
  have := s.bp
  unfold force potential offset pole
  field_simp;ring

theorem dom (hl : l∈Ico 0 s.M) (hn : s.M<n) :
    0 ≤ s.ratio l n ∧ s.ratio l n<1 ∧ s.density l < s.density n := by
  have hp := s.mp'.trans hn
  have hq := Real.rpow_pos_of_pos hp s.a
  have h₀ := Real.rpow_nonneg hl.1 s.a
  have ht := Real.rpow_lt_rpow hl.1 (hl.2.trans hn) s.ap
  exact ⟨div_nonneg h₀ hq.le,(div_lt_one hq).mpr ht,ht⟩

theorem gap (hl : l∈Ico 0 s.M) (hn : s.M<n) (he : s.potential l = s.potential n) :
    s.force n-s.force l =
      (s.density n-s.density l)*(s.offset+s.pole*s.secant l n) := by
  have ht := (s.dom hl hn).2.2
  have hh : 0<s.density n := Real.rpow_pos_of_pos (s.mp'.trans hn) _
  have hu := hl.2
  rw [s.decomposition hn.ne',s.decomposition hu.ne,he]
  unfold secant ratio
  have ho := sub_ne_zero.mpr hu.ne
  field_simp;ring

theorem decreases (hl : l∈Ico 0 s.M) (hn : s.M<n) (hu : 0≤u) (hv : u≤l) (hw : n≤v) :
    s.secant u v ≤ s.secant l n := by
  have a := s.ap
  have hm := s.mp'
  have h₁ := hu.trans hv
  have ht := hm.trans hn
  have hp := s.dom hl hn
  have hq := s.dom ⟨hu,hv.trans_lt hl.2⟩ (hn.trans_le hw)
  have he : s.ratio u v ≤ s.ratio l n := by
    unfold ratio density
    gcongr
  have ha := sub_pos.mpr hn
  have hb := sub_pos.mpr hl.2
  have hc := sub_pos.mpr hp.2.1
  have hd := hp.1
  have hr := hq.1
  unfold secant
  gcongr

theorem signs (hn : n∈Ioo s.M s.N) : s.force 0=0 ∧ 0<s.force n := by
  constructor
  · simp [force,density,Real.zero_rpow s.ap.ne']
  have hu : 0 < s.density n := Real.rpow_pos_of_pos (s.mp'.trans hn.1) _
  exact div_pos (mul_pos_of_neg_of_neg
   (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos s.cp) s.bp) hu)
   (mul_neg_of_pos_of_neg (sub_pos.mpr (s.mark.trans_lt hn.1)) (sub_neg.mpr hn.2)))
   (sub_pos.mpr hn.1)
end Profile

open FourCycles.DoubleParams (Pullback)
namespace Profile
variable (s : Profile)
def height (x : ℝ) := s.potential x-s.potential s.M
def rate (x : ℝ) := s.B*(x-s.M)*s.density x/x

theorem densityC : Continuous s.density := Real.continuous_rpow_const s.ap.le
theorem dd (hx : 0 < x) : HasDerivAt s.density (s.a*s.density x/x) x := by
  rw [density,mul_div_assoc,←Real.rpow_sub_one hx.ne']
  exact Real.hasDerivAt_rpow_const (.inl hx.ne')

theorem hC : Continuous s.height :=
 (((continuous_const.mul s.densityC).mul ((continuous_id.div_const _).sub continuous_const)).sub continuous_const)

theorem hd (hx : 0 < x) : HasDerivAt s.height (s.rate x) x := by
  have hd := (((s.dd hx).const_mul s.B).fun_mul
    (((hasDerivAt_id' x).div_const (s.a+1)).sub_const (s.M/s.a))).sub_const (s.potential s.M)
  have ha := s.ap
  refine hd.congr_deriv ?_
  unfold rate;field_simp;ring

theorem rate_ne (hx : 0 < x) (hy : x≠s.M) : s.rate x≠0 := by
  exact div_ne_zero (mul_ne_zero (mul_ne_zero s.bp.ne' (sub_ne_zero.mpr hy))
    (Real.rpow_pos_of_pos hx s.a).ne') hx.ne'

theorem dec : StrictAntiOn s.height (Icc 0 s.M) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) s.hC.continuousOn
  rw [interior_Icc]
  intro t ht
  rw [(s.hd ht.1).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg s.bp (sub_neg.mpr ht.2))
    (Real.rpow_pos_of_pos ht.1 _)) ht.1

theorem inc (u : ℝ) : StrictMonoOn s.height (Icc s.M u) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) s.hC.continuousOn
  rw [interior_Icc]
  intro t ht
  have hx := s.mp'.trans ht.1
  rw [(s.hd hx).deriv]
  exact div_pos (mul_pos (mul_pos s.bp (sub_pos.mpr ht.1)) (Real.rpow_pos_of_pos hx _)) hx

theorem zero : s.height s.M=0 := sub_self _
theorem hpos : 0 < s.height 0 := by
  have hm := s.mp'
  simpa only [s.zero] using (s.dec ⟨le_rfl,hm.le⟩ ⟨hm.le,le_rfl⟩ hm)
theorem kpos (hu : s.M < u) : 0 < s.height u := by
  simpa only [s.zero] using (s.inc u ⟨le_rfl,hu.le⟩ ⟨hu.le,le_rfl⟩ hu)

def left := Pullback s.height 0 s.M 0 (s.height 0)
def right (u : ℝ) := Pullback s.height s.M u 0 (s.height u)

theorem li (z : s.left) (hx : x∈Ioc 0 (s.height 0)) : z.x x∈Ico 0 s.M := by
  have ht := z.closed (Ioc_subset_Icc_self hx)
  have hh := z.right _ (Ioc_subset_Icc_self hx)
  refine ⟨ht.1,ht.2.lt_of_ne ?_⟩
  intro he;rw [he,s.zero] at hh;exact hx.1.ne hh

theorem re (z : s.right u) (hu : u < s.N) (hx : x∈Ioc 0 (s.height u)) : z.x x∈Ioo s.M s.N := by
  have ht := z.closed (Ioc_subset_Icc_self hx)
  have hh := z.right _ (Ioc_subset_Icc_self hx)
  refine ⟨ht.1.lt_of_ne ?_,ht.2.trans_lt hu⟩
  intro he;rw [←he,s.zero] at hh;exact hx.1.ne hh

theorem falls (hMN:s.M<s.N) (i : s.left) (e : s.right u) (hu : u < s.N) :
    Falling (s.height 0) (s.height u) (s.force ∘ i.x) (s.force ∘ e.x) := by
  have key (x : ℝ) (hx : x∈Ioc 0 (s.height 0)) (he : x∈Ioc 0 (s.height u)) :
       s.force (i.x x) < s.force (e.x x) ↔ 0 < s.offset+s.pole*s.secant (i.x x) (e.x x) := by
    have hh := s.li i hx
    have hk := (s.re e hu he).1
    have hp := (i.right _ (Ioc_subset_Icc_self hx)).trans (e.right _ (Ioc_subset_Icc_self he)).symm
    unfold height at hp
    rw [←sub_pos,s.gap hh hk (sub_left_inj.mp hp),
      mul_pos_iff_of_pos_left (sub_pos.mpr (s.dom hh hk).2.2)]
  intro x y hx hy hl hr he
  have ha := hx.trans hy
  have hi : x∈Ioc 0 (s.height 0) := ⟨hx,hy.le.trans hl⟩
  have hu' : x∈Ioc 0 (s.height u) := ⟨hx,hy.le.trans hr⟩
  have h₀ : i.x y ≤ i.x x := by
    apply ((s.dec.lt_iff_gt (i.closed (Ioc_subset_Icc_self hi)) (i.closed ⟨ha.le,hl⟩)).mp ?_).le
    rwa [i.right _ (Ioc_subset_Icc_self hi),i.right _ ⟨ha.le,hl⟩]
  have h₁ : e.x x ≤ e.x y := by
    apply (((s.inc u).lt_iff_lt (e.closed (Ioc_subset_Icc_self hu')) (e.closed ⟨ha.le,hr⟩)).mp ?_).le
    rwa [e.right _ (Ioc_subset_Icc_self hu'),e.right _ ⟨ha.le,hr⟩]
  have hd := s.decreases (s.li i hi) (s.re e hu hu').1 (s.li i ⟨ha,hl⟩).1 h₀ h₁
  exact (key _ hi hu').mpr (((key _ ⟨ha,hl⟩ ⟨ha,hr⟩).mp he).trans_le
      (add_le_add_right (mul_le_mul_of_nonneg_left hd (s.pole_pos hMN)) _))

end Profile
variable {s : Profile} {ε : ℝ}

def velocity (s : Profile) (x y : ℝ) :=
    -s.a*x^2 + s.B*(y-s.M)*x + s.C*(y-s.m)*(y-s.N)

structure Branch (s : Profile) (u ε : ℝ) where
  pos : 0 < u
  sign : ε^2=1
  X : ℝ → ℝ
  cont : ContinuousOn (fun y => s.density y*(ε*X y)) (Icc 0 u)
  path : ∀ y∈Ioo 0 u, 0 < ε*X y
  stop : X u=0
  ode : ∀ y∈Ioo 0 u, HasDerivAt X (velocity s (X y) y/(X y*y)) y

namespace Branch
variable (w : Branch s u ε)
def speed (x : ℝ) := s.density x*(ε*w.X x)
theorem cont' : ContinuousOn w.speed (Icc 0 u) := w.cont
theorem start : w.speed 0=0 := by simp [speed,Profile.density,Real.zero_rpow s.ap.ne']
theorem end_zero : w.speed u=0 := by simp [speed,w.stop]
theorem positive (hx : x∈Ioo 0 u) : 0 < w.speed x :=
   mul_pos (Real.rpow_pos_of_pos hx.1 _) (w.path _ hx)
theorem energy (hx : x∈Ioo 0 u) (he : x≠s.M) :
    HasDerivAt (fun y => w.speed y^2/2) ((ε*w.speed x-s.force x)*s.rate x) x := by
  have ht := (s.dd hx.1).fun_mul ((w.ode _ hx).const_mul ε)
  refine ((ht.fun_pow 2).div_const 2).congr_deriv ?_
  have hz : w.X x≠0 := right_ne_zero_of_mul (w.path _ hx).ne'
  have hb := s.bp
  have hn := hx.1
  unfold speed Profile.force Profile.rate velocity
  norm_num
  field_simp
  ring_nf
  simp only [w.sign,mul_one]

theorem composed {a b H : ℝ} (l : Pullback s.height a b 0 H)
    (ht : ∀ x∈Ioo 0 H, l.x x∈Ioo 0 u) (hx : x∈ Ioo 0 H) :
    HasDerivAt (fun y => (w.speed (l.x y))^2/2)
      (ε*w.speed (l.x x)-s.force (l.x x)) x := by
  have hy := ht _ hx
  have hd : l.x x≠s.M := by
    intro hu
    have hh := l.right _ (Ioo_subset_Icc_self hx)
    rw [hu,s.zero] at hh
    exact hx.1.ne hh
  have he := s.rate_ne hy.1 hd
  have hg := (w.energy hy hd).comp x (l.deriv hx (s.hd hy.1) he)
  exact hg.congr_deriv (mul_inv_cancel_right₀ he _)

def leg {a b H : ℝ} (l : Pullback s.height a b 0 H) (hH : 0 < H) (ha : 0 ≤ a) (hb : b ≤ u)
    (h₀ : l.x 0∈Ioo 0 u) (h₁ : w.speed (l.x H)=0) : Leg H ε (s.force ∘ l.x) where
  v := w.speed ∘ l.x
  H := hH
  cont := (w.cont'.mono (Icc_subset_Icc ha hb)).comp l.cont l.closed
  rest := h₁
  pos x hx := by
    rcases hx.1.eq_or_lt with hh|hh
    · rw [←hh];exact w.positive h₀
    exact w.positive (Ioo_subset_Ioo ha hb (l.interior ⟨hh,hx.2⟩))
  ode x hx := w.composed l (fun _ h => Ioo_subset_Ioo ha hb (l.interior h)) hx
end Branch

theorem cross (w : Branch s u (-1)) (z : Branch s u 1) : s.M < u := by
  by_contra! bad
  let J := fun x => w.speed x^2/2-z.speed x^2/2
  have h : J 0 < J u := by
    apply FourCycles.Excursion.rises w.pos
      (((w.cont'.pow 2).div_const 2).sub ((z.cont'.pow 2).div_const 2))
    intro x hx
    have he := hx.2.trans_le bad
    have hd := ((w.energy hx he.ne).fun_sub (z.energy hx he.ne)).deriv
    have hv : s.rate x < 0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg s.bp (sub_neg.mpr he)) (Real.rpow_pos_of_pos hx.1 _)) hx.1
    change 0 < deriv J x
    change deriv J x=_ at hd
    rw [hd]
    linarith only [mul_neg_of_pos_of_neg (w.positive hx) hv,mul_neg_of_pos_of_neg (z.positive hx) hv]
  unfold J at h
  rw [w.start,z.start,w.end_zero,z.end_zero] at h
  exact lt_irrefl _ h

/-- Each weighted speed extends continuously to the edge. No bound on the
    physical or transformed times is required at either endpoint. -/
theorem excludes (w : Branch s u (-1)) (z : Branch s u 1) (hu : u < s.N) : False := by
  have hm := cross w z
  obtain ⟨i⟩ : Nonempty s.left :=
      Pullback.of_anti s.mp'.le s.hC.continuousOn s.dec rfl s.zero
  obtain ⟨e⟩ : Nonempty (s.right u) :=
      Pullback.of_mono hm.le s.hC.continuousOn (s.inc u) s.zero rfl
  have hi : i.x 0=s.M := by simpa [s.zero] using i.left s.M ⟨s.mp'.le,le_rfl⟩
  have he : e.x 0=s.M := by simpa [s.zero] using e.left s.M ⟨le_rfl,hm.le⟩
  have hi' : i.x (s.height 0)=0 := i.left _ ⟨le_rfl,s.mp'.le⟩
  have he' : e.x (s.height u)=u := e.left _ ⟨hm.le,le_rfl⟩
  have hp : s.M∈Ioo 0 u := ⟨s.mp',hm⟩
  let f (ε : ℝ) (d : Branch s u ε) :=
      d.leg i s.hpos le_rfl hm.le (by rwa [hi]) (by rw [hi',d.start])
  let g (ε : ℝ) (d : Branch s u ε) :=
      d.leg e (s.kpos hm) s.mp'.le le_rfl (by rwa [he]) (by rw [he',d.end_zero])
  have hl (ε : ℝ) (d : Branch s u ε) : (f ε d).v 0=(g ε d).v 0 := by
     change d.speed (i.x 0)=d.speed (e.x 0)
     rw [hi,he]
  apply TridentTerminal.excludes ⟨f _ w,f _ z⟩ ⟨g _ w,g _ z⟩
    (hl _ w) (hl _ z) (s.falls (hm.trans hu) i e hu)
  intro ht
  have hy := s.signs (s.re e hu ⟨s.hpos,ht⟩)
  change s.force (i.x (s.height 0)) < s.force (e.x (s.height 0))
  rw [hi',hy.1]
  exact hy.2

end TridentBranch
