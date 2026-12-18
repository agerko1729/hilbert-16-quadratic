import LinePower261

/-! Positive periodic graphs cross y=1. The restrictions to
either side determine matched flights for the comparison
theorems of the four-cycle development. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Line
open FourCycles (DoubleParams)
open FourCycles.DoubleParams (Graph Pullback)
variable {p : DoubleParams} {m x y z : ℝ} {g : Graph p m}

theorem balance (g : Graph p m) : g.I g.l = 0 ∧ g.I g.h = 0 := by
  simp [Graph.I,g.ul,g.uh,g.dl,g.dh]

theorem Shape.cross (h : Shape p) (g : Graph p m) : 1 ∈ Ioo g.l g.h := by
  obtain ⟨r,hr,he⟩ := exists_deriv_eq_zero g.lh g.Ic ((balance g).1.trans (balance g).2.symm)
  have hp := g.lp.trans hr.1
  rw [(g.Id hr).deriv] at he
  have hb := neg_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (g.Wp hr).ne')
  rw [h.Fd hp,div_eq_zero_iff,mul_eq_zero] at hb
  have ht := sub_eq_zero.mp ((hb.resolve_right hp.ne').resolve_right (Ppos p hp).ne')
  rwa [ht] at hr

theorem H1 (p : DoubleParams) : H p 1 = 0 := sub_self _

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
      exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hb) (Ppos p ha).ne') ha.ne'
    simpa only [neg_neg,one_div] using s.deriv ht (h.Hderiv ha) he
  · intro t ht
    obtain ⟨ha,hb⟩ := hs t ht
    rw [DoubleParams.A,h.zero,sub_zero]
    exact mul_ne_zero (sub_ne_zero.mpr hb) ha.ne'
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

end Chambers.Line
