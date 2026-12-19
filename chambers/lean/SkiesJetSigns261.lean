import SkiesMiddleLift261

/-! A third derivative with a single downward sign change determines
the strict interpolation error even at the two repeated nodes. -/
open Set
noncomputable section
namespace Chambers.Skies.Median.Jet
abbrev R := ℝ→ℝ
def D (f g : R) := ∀x,0<x→HasDerivAt f (g x) x
variable {a b c x : ℝ} {f g h j : R}

theorem D.value (d : D f g) (ha : 0<a) (hab : a<b) :
    ∃x∈Ioo a b,g x*(b-a)=f b-f a := by
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope f hab
    (fun z hz=>(d z (ha.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun z hz=>(d z (ha.trans hz.1)).differentiableAt.differentiableWithinAt)
  rw [(d t (ha.trans ht.1)).deriv] at he
  exact ⟨t,ht,(eq_div_iff (sub_pos.mpr hab).ne').mp he⟩
theorem D.zero (d : D f g) (ha : 0<a) (hab : a<b) (he : f a=f b) :
    ∃x∈Ioo a b,g x=0 := by
  obtain ⟨t,ht,hd⟩ := d.value ha hab
  rw [he,sub_self] at hd
  exact ⟨t,ht,(mul_eq_zero.mp hd).resolve_right (sub_pos.mpr hab).ne'⟩
theorem D.gain (d : D f g) (ha : 0<a) (hab : a<b) (ht : ∀x∈Ioo a b,0<g x) : f a<f b := by
  obtain ⟨t,hx,he⟩ := d.value ha hab
  exact sub_pos.mp (he ▸ mul_pos (ht t hx) (sub_pos.mpr hab))
theorem D.loss (d : D f g) (ha : 0<a) (hab : a<b) (ht : ∀x∈Ioo a b,g x<0) : f b<f a := by
  obtain ⟨t,hx,he⟩ := d.value ha hab
  exact sub_neg.mp (he ▸ mul_neg_of_neg_of_pos (ht t hx) (sub_pos.mpr hab))
def Split (g : R) (c b : ℝ) :=
  (∀x∈Ioo 1 c,0<g x) ∧ (∀x∈Ioc c b,g x<0)
theorem D.down (d : D f g) (he : Split g a b) (ht : a∈Ioo 1 c) (hb : c≤b)
    (hu : f 1=0) (hv : f c=0) : Split f c b := by
  constructor
  · intro z hz
    rcases le_or_gt z a with ha|ha
    · exact hu ▸ d.gain zero_lt_one hz.1 (fun t hi=>he.1 t ⟨hi.1,hi.2.trans_le ha⟩)
    exact hv ▸ d.loss (zero_lt_one.trans hz.1) hz.2 (fun t hi=>he.2 t ⟨ha.trans hi.1,hi.2.le.trans hb⟩)
  intro z hz
  exact hv ▸ d.loss (zero_lt_one.trans (ht.1.trans ht.2)) hz.1
    (fun t hi=>he.2 t ⟨ht.2.trans hi.1,hi.2.le.trans hz.2⟩)

structure Ladder (f g h j : R) : Prop where
  d : D f g
  e : D g h
  l : D h j
  start : f 1=0
  slope : g 1=0
  bend : h 1=0
theorem Ladder.hit (p : Ladder f g h j) (hb : 1<b)
    (hs : ∀x∈Ioo 1 b,0<j x) : 0<f b := by
  rw [←p.start];apply p.d.gain zero_lt_one hb
  intro y hy;rw [←p.slope];apply p.e.gain zero_lt_one hy.1
  intro z hz;rw [←p.bend];apply p.l.gain zero_lt_one hz.1
  exact fun t ht=>hs t ⟨ht.1,ht.2.trans (hz.2.trans hy.2)⟩
theorem Ladder.miss (p : Ladder f g h j) (hb : 1<b)
    (hs : ∀x∈Ioo 1 b,j x<0) : f b<0 := by
  rw [←p.start];apply p.d.loss zero_lt_one hb
  intro y hy;rw [←p.slope];apply p.e.loss zero_lt_one hy.1
  intro z hz;rw [←p.bend];apply p.l.loss zero_lt_one hz.1
  exact fun t ht=>hs t ⟨ht.1,ht.2.trans (hz.2.trans hy.2)⟩

def Descends (j : R) (b : ℝ) := ∀x∈Ioo 1 b,j x=0 →
  (∀y∈Ioo 0 x,0<j y) ∧ (∀y∈Ioc x b,j y<0)
structure Sign (f g j : R) (b : ℝ) : Prop where
  one : 0<j 1
  endPt : g b<0
  around : ∀x∈Ioo 0 b,x≠1→0<(x-1)*f x

theorem Ladder.sign (p : Ladder f g h j) (hb : 1<b) (he : f b=0)
    (hd : Descends j b) : Sign f g j b := by
  obtain ⟨x,hx,hx'⟩ := p.d.zero zero_lt_one hb (p.start.trans he.symm)
  obtain ⟨y,hy,hy'⟩ := p.e.zero zero_lt_one hx.1 (p.slope.trans hx'.symm)
  obtain ⟨z,hz,hz'⟩ := p.l.zero zero_lt_one hy.1 (p.bend.trans hy'.symm)
  have hg := hd z ⟨hz.1,hz.2.trans (hy.2.trans hx.2)⟩ hz'
  have hi : Split j z b := ⟨fun t ht=>hg.1 t ⟨zero_lt_one.trans ht.1,ht.2⟩,hg.2⟩
  have hj := p.l.down hi hz (hy.2.trans hx.2).le p.bend hy'
  have hk := p.e.down hj hy hx.2.le p.slope hx'
  have hm := p.d.down hk hx le_rfl p.start he
  refine ⟨hg.1 1 ⟨zero_lt_one,hz.1⟩,hk.2 b ⟨hx.2,le_rfl⟩,?_⟩
  intro u hu hv
  rcases lt_or_gt_of_ne hv with hv|hv
  · apply mul_pos_of_neg_of_neg (sub_neg.mpr hv)
    rw [←p.start];apply p.d.gain hu.1 hv
    intro t ht;rw [←p.slope];apply p.e.loss (hu.1.trans ht.1) ht.2
    intro r hr;rw [←p.bend];apply p.l.gain ((hu.1.trans ht.1).trans hr.1) hr.2
    exact fun l hl=>hg.1 l ⟨((hu.1.trans ht.1).trans hr.1).trans hl.1,hl.2.trans hz.1⟩
  exact mul_pos (sub_pos.mpr hv) (hm.1 u ⟨hv,hu.2⟩)
end Chambers.Skies.Median.Jet