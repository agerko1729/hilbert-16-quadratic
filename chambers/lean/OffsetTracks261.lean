import OffsetGraph261
import LineMatch261

/-! Matched wings when only one damping level is positive. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Offset
open FourCycles (DoubleParams)
open FourCycles.DoubleParams (Graph Pullback)
open Chambers.Line (H H1 Wings Flight Contact balance)
variable {p : DoubleParams} {m x y z : ℝ} {g : Graph p m}

structure Shape (p : DoubleParams) : Prop where
  opp : p.opposite

def P (p : DoubleParams) (y : ℝ) := (y-p.K)*p.S y / y^2
abbrev slope := DoubleParams.slope

namespace Shape
variable (h : Shape p)
include h
theorem away (hy : 0 < y) : p.K < y := h.opp.1.trans hy

theorem Ppos (hy : 0 < y) : 0 < P p y :=
  div_pos (mul_pos (sub_pos.mpr (h.away hy)) (p.S_pos hy)) (sq_pos_of_pos hy)

theorem Fd (hy : 0 < y) : p.Fd y = (y-1) * P p y / y := by
  unfold DoubleParams.Fd DoubleParams.A P
  field_simp

theorem Hderiv (hy : 0 < y) : HasDerivAt (H p) (p.Fd y) y :=
  (p.F_deriv_offset h.opp hy).sub_const _

theorem curve (hy : 0 < y) (hn : y ≠ 1) :
    HasDerivAt (fun x => -p.D x) (p.Fd y * slope p y) y := by
  apply (p.D_deriv_offset h.opp hy hn (h.away hy).ne').neg.congr_deriv
  unfold slope
  ring

theorem sign (hy : 0 < y) : 0 < p.Fd y ↔ 1 < y := by
  rw [h.Fd hy,div_pos_iff_of_pos_right hy,mul_pos_iff_of_pos_right (h.Ppos hy),sub_pos]

theorem neg (hy : 0 < y) : p.Fd y < 0 ↔ y < 1 := by
  rw [h.Fd hy,div_lt_iff₀ hy,zero_mul,←zero_mul (P p y),mul_lt_mul_iff_left₀ (h.Ppos hy),sub_neg]


end Shape

theorem Shape.cross (h : Shape p) (g : Graph p m) : 1 ∈ Ioo g.l g.h := by
  obtain ⟨r,hr,he⟩ := exists_deriv_eq_zero g.lh g.Ic ((balance g).1.trans (balance g).2.symm)
  have hp := g.lp.trans hr.1
  rw [(g.Id hr).deriv] at he
  have hb := neg_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (g.Wp hr).ne')
  rw [h.Fd hp,div_eq_zero_iff,mul_eq_zero] at hb
  have ht := sub_eq_zero.mp ((hb.resolve_right hp.ne').resolve_right (h.Ppos hp).ne')
  rwa [ht] at hr

theorem Shape.track (h : Shape p) (g : Graph p m) (hx : g.l ≤ x) (hy : y ≤ g.h)
    (h₁ : 1 ∈ Icc x y) (h₂ : 1 ∉ Ioo x y) (hz : z ∈ Icc x y)
    (hi : g.I z = 0) (hp : 0 < H p z)
    (s : Pullback (H p) x y 0 (H p z)) :
    ∃ t : g.Track (-1) 1 x y, t.u t.h = z := by
  have hd : s.x 0 = 1 := (congrArg s.x (H1 p).symm).trans (s.left _ h₁)
  have hu := s.left _ hz
  have hr : MapsTo s.x (Ioo 0 (H p z)) (Ioo g.l g.h) := fun _ ht =>
    ⟨hx.trans_lt (s.interior ht).1,(s.interior ht).2.trans_le hy⟩
  have hs (r) (ht : r ∈ Ioo 0 (H p z)) : 0 < s.x r ∧ s.x r ≠ 1 :=
    ⟨g.lp.trans (hr ht).1,fun e => h₂ (e ▸ s.interior ht)⟩
  refine ⟨⟨H p z,hp,s.x,s.cont,fun _ ht => ⟨hx.trans (s.closed ht).1,(s.closed ht).2.trans hy⟩,
    s.interior,hr,?_,?_,?_,hd,by rw [hu,hi]⟩,hu⟩
  · intro t ht
    obtain ⟨ha,hb⟩ := hs t ht
    have he : p.Fd (s.x t) ≠ 0 := by
      rw [h.Fd ha]
      exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hb) (h.Ppos ha).ne') ha.ne'
    simpa only [neg_neg,one_div] using s.deriv ht (h.Hderiv ha) he
  · intro t ht
    obtain ⟨ha,hb⟩ := hs t ht
    rw [DoubleParams.A]
    exact mul_ne_zero (sub_ne_zero.mpr hb) (sub_pos.mpr (h.away ha)).ne'
  intro t ht
  have he := s.right t ht
  unfold H at he
  linarith

theorem Shape.ltracks (h : Shape p) (g : Graph p m) :
    ∃ t : g.Track (-1) 1 g.l 1, t.u t.h = g.l := by
  obtain ⟨ha,hb⟩ := h.cross g
  have hc : ContinuousOn (H p) (Icc g.l 1) := fun _ hy =>
    (h.Hderiv (g.lp.trans_le hy.1)).continuousAt.continuousWithinAt
  have hm : StrictAntiOn (H p) (Icc g.l 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc
    rw [interior_Icc]
    intro y hy
    have ht := g.lp.trans hy.1
    rw [(h.Hderiv ht).deriv,h.neg ht]
    exact hy.2
  have hp := hm ⟨le_rfl,ha.le⟩ ⟨ha.le,le_rfl⟩ ha
  rw [H1] at hp
  obtain ⟨s⟩ := Pullback.of_anti ha.le hc hm rfl (H1 p)
  exact h.track g le_rfl hb.le ⟨ha.le,le_rfl⟩ (by simp) ⟨le_rfl,ha.le⟩ (balance g).1 hp s

theorem Shape.rtracks (h : Shape p) (g : Graph p m) :
    ∃ t : g.Track (-1) 1 1 g.h, t.u t.h = g.h := by
  obtain ⟨ha,hb⟩ := h.cross g
  have hc : ContinuousOn (H p) (Icc 1 g.h) := fun _ hy =>
    (h.Hderiv (zero_lt_one.trans_le hy.1)).continuousAt.continuousWithinAt
  have hm : StrictMonoOn (H p) (Icc 1 g.h) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
    rw [interior_Icc]
    intro y hy
    have ht := zero_lt_one.trans hy.1
    rw [(h.Hderiv ht).deriv,h.sign ht]
    exact hy.1
  have hp := hm ⟨le_rfl,hb.le⟩ ⟨hb.le,le_rfl⟩ hb
  rw [H1] at hp
  obtain ⟨s⟩ := Pullback.of_mono hb.le hc hm (H1 p) rfl
  exact h.track g ha.le le_rfl ⟨le_rfl,hb.le⟩ (by simp) ⟨hb.le,le_rfl⟩ (balance g).2 hp s

theorem Shape.dQ (h : Shape p) (v : g.Track (-1) 1 x y) {t : ℝ} (ht : t ∈ Ioo 0 v.h) :
    HasDerivAt v.Q (slope p (v.u t)) t := by
  have hp := g.lp.trans (v.interior ht).1
  have hn : v.u t ≠ 1 := by
    intro he; have hc := v.away t ht; simp [he,DoubleParams.A] at hc
  have he : v.Q = (fun y => -p.D y) ∘ v.u := by ext; simp [Graph.Track.Q]
  rw [he]
  apply ((h.curve hp hn).comp t (v.ud t ht)).congr_deriv
  field_simp [v.Fd_ne ht]

variable {a b t : ℝ}

theorem Shape.wings (h : Shape p) (g : Graph p m) : Nonempty (Wings g) := by
  obtain ⟨v,hv⟩ := h.ltracks g
  obtain ⟨w,hw⟩ := h.rtracks g
  exact ⟨⟨v,w,hv,hw⟩⟩

theorem decr (w : Wings g) (h : Shape p) : StrictAntiOn w.L.u (Icc 0 w.L.h) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) w.L.uc
  rw [interior_Icc]
  intro t ht
  rw [(w.L.ud t ht).deriv,neg_neg]
  exact one_div_neg.mpr ((h.neg (g.lp.trans (w.L.interior ht).1)).mpr (w.L.in_pair ht).2)

theorem incr (w : Wings g) (h : Shape p) : StrictMonoOn w.R.u (Icc 0 w.R.h) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) w.R.uc
  rw [interior_Icc]
  intro t ht
  rw [(w.R.ud t ht).deriv,neg_neg]
  exact one_div_pos.mpr ((h.sign (g.lp.trans (w.R.interior ht).1)).mpr (w.R.in_pair ht).1)

theorem touches (w : Wings g) (h : Shape p) : ∃ l r, Contact p l r := by
  obtain ⟨s,hs,hs'⟩ := w.L.not_ordered w.R (by norm_num) (by rw [w.right,g.Wh])
  obtain ⟨t,ht,ht'⟩ := w.R.not_ordered w.L (by norm_num) (by rw [w.left,g.Wl])
  rw [min_comm] at ht
  obtain ⟨u,hu,he⟩ := isPreconnected_Ioo.intermediate_value₂ hs ht
    (fun _ hv => (h.dQ w.L ⟨hv.1,hv.2.trans_le (min_le_left _ _)⟩).continuousAt.continuousWithinAt)
    (fun _ hv => (h.dQ w.R ⟨hv.1,hv.2.trans_le (min_le_right _ _)⟩).continuousAt.continuousWithinAt)
    hs' ht'
  exact ⟨_,_,w.contact hu he⟩

def Bound (v : Flight g a b) (w : Flight g x y) :=
    (∀ t ∈ Ioo 0 (min v.h w.h), v.Q t = w.Q t → ∀ s ∈ Ioo t v.h, slope p (v.u s) < 1/4) ∨
      ((∀ t ∈ Ioo 0 v.h, 0 < v.Q t) ∧ AntitoneOn (fun t => v.Q t/t) (Ioo 0 v.h))

theorem duration (h : Shape p) (v : Flight g a b) (w : Flight g x y)
    (hu : g.u.v (v.u v.h) = 0) (hd : g.d.v (v.u v.h) = 0)
    (hc : ∀ t ∈ Ioo 0 (min v.h w.h), v.Q t = w.Q t → slope p (v.u t) < slope p (w.u t))
    (hb : Bound v w) : g.τ (v.u v.h) < g.τ (w.u w.h) := by
  obtain ⟨A⟩ := v.realize (by norm_num)
  obtain ⟨B⟩ := w.realize (by norm_num)
  have he := w.not_ordered v (by norm_num) (by simp [Graph.W,hu,hd])
  rw [min_comm] at he
  have eq₀ : A.f.n.speed 0 = B.f.n.speed 0 ∧ A.f.p.speed 0 = B.f.p.speed 0 :=
    ⟨A.n₀.trans B.n₀.symm,A.p₀.trans B.p₀.symm⟩
  have hf : ∀ t ∈ Ioo 0 A.f.h, DifferentiableAt ℝ v.Q t := by
    rw [A.h]; exact fun _ ht => (h.dQ _ ht).differentiableAt
  have hg : ∀ t ∈ Ioo 0 B.f.h, DifferentiableAt ℝ w.Q t := by
    rw [B.h]; exact fun _ ht => (h.dQ _ ht).differentiableAt
  have step (t) (ht : t ∈ Ioo 0 (min v.h w.h)) (hh : v.Q t = w.Q t) : deriv v.Q t < deriv w.Q t := by
    rw [(h.dQ v ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩).deriv,
      (h.dQ w ⟨ht.1,ht.2.trans_le (min_le_right _ _)⟩).deriv]
    exact hc t ht hh
  have dur : B.f.duration < A.f.duration := by
    rcases hb with hb | ⟨hpos,hr⟩
    · apply A.f.longer_after B.f eq₀ (A.rest hu hd) B.loss (by rwa [A.h,B.h]) hf hg
      rw [A.h,B.h]
      exact fun t ht hh => ⟨step t ht hh, fun s hs =>
        (h.dQ v ⟨ht.1.trans hs.1,hs.2⟩).deriv.symm ▸ hb t ht hh s hs⟩
    apply A.f.longer_ratio B.f eq₀ (A.rest hu hd) B.loss (by rwa [A.h,B.h]) hf hg
    · rw [A.h,B.h]; exact step
    · rwa [A.h]
    · rwa [A.h]
  rw [A.eq,B.eq] at dur
  linarith only [dur]

end Chambers.Offset
