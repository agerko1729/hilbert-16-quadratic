import Spiral261

/-! Compactified edge-limit points in disjoint open halves of
the equator. The increasing primitive forces stationarity if
each half has at most one possible stationary endpoint. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Lift Limit
variable {f g : Coeff} {K : Set Plane} {z : ℝ → Space} {p q : Space} {Y : Space → ℝ}

def halfEdge (z : ℝ → Space) (Y : Space → ℝ) := edgeLimit z ∩ {q | 0 ≤ Y q}

theorem halfEdge.compact_set (h : Trajectory f z) (hc : Continuous Y) : IsCompact (halfEdge z Y) :=
  (edgeLimit.compact_set h).inter_right (isClosed_le continuous_const hc)

theorem halfEdge.tangent (h : Trajectory f z) (hc : Continuous Y) (hn : ∀ q ∈ edgeLimit z, Y q ≠ 0)
    (hq : q ∈ halfEdge z Y) (hm : compact f q ≠ 0) :
    ∃ p ∈ halfEdge z Y, ∃ r ∈ halfEdge z Y, primitive f p < primitive f q ∧ primitive f q < primitive f r := by
  obtain ⟨x,hx,he,ht⟩ := travels h.solution hq.1.1
  have hy := hx.trajectory (by rw [he]; exact hm)
  have hw (t : ℝ) : (x t).2 = 0 := by
    rcases (hy.mem t).2.eq_or_lt with he'|he'
    · exact he'.symm
    have hp := hy.height_pos he' 0
    rw [he,hq.1.2] at hp
    exact (lt_irrefl _ hp).elim
  have hY : 0 < Y (x 0) := by rw [he]; exact lt_of_le_of_ne' hq.2 (hn _ hq.1)
  have hj : ∀ᶠ t in 𝓝 0, x t ∈ halfEdge z Y :=
    (continuousAt_const.eventually_lt (hc.comp hy.cont).continuousAt hY).mono
      fun t ht' => ⟨⟨ht _,hw _⟩,ht'.le⟩
  obtain ⟨a,ha,ha'⟩ := (eventually_mem_nhdsWithin.and (hj.filter_mono (nhdsWithin_le_nhds (s:=Iio 0)))).exists
  obtain ⟨b,hb,hb'⟩ := (eventually_mem_nhdsWithin.and (hj.filter_mono (nhdsWithin_le_nhds (s:=Ioi 0)))).exists
  refine ⟨x a,ha',x b,hb',?_,?_⟩
  · rw [←he]; exact hy.boundary_increase hw ha
  rw [←he]; exact hy.boundary_increase hw hb

theorem halfEdge.stationary (h : Trajectory f z) (hc' : Continuous Y) (hx : ∀ q ∈ edgeLimit z, Y q ≠ 0)
    (hu : ∀ q ∈ halfEdge z Y, ∀ p ∈ halfEdge z Y, compact f q = 0 → compact f p = 0 → q = p)
    (hq : q ∈ halfEdge z Y) : compact f q = 0 := by
  have hc := halfEdge.compact_set h hc'
  obtain ⟨a,ha,hmin⟩ := hc.exists_isMinOn ⟨q,hq⟩ (continuous_primitive f).continuousOn
  obtain ⟨b,hb,hmax⟩ := hc.exists_isMaxOn ⟨q,hq⟩ (continuous_primitive f).continuousOn
  have ha' : compact f a = 0 := by
    by_contra hn
    obtain ⟨p,hp,_,_,he,_⟩ := halfEdge.tangent h hc' hx ha hn
    exact he.not_ge (hmin hp)
  have hb' : compact f b = 0 := by
    by_contra hn
    obtain ⟨_,_,p,hp,_,he⟩ := halfEdge.tangent h hc' hx hb hn
    exact he.not_ge (hmax hp)
  rw [hu _ ha _ hb ha' hb'] at hmin
  by_contra hn
  obtain ⟨p,hp,_,_,he,_⟩ := halfEdge.tangent h hc' hx hq hn
  exact he.not_ge ((hmax hq).trans (hmin hp))

theorem edgeLimit.split (h : Trajectory f z) (hc : Continuous Y) (hn : ∀ q ∈ edgeLimit z, Y q ≠ 0)
    (hu : ∀ q ∈ edgeLimit z, ∀ p ∈ edgeLimit z, compact f q = 0 → compact f p = 0 → 0 ≤ Y p*Y q → q = p)
    (hq : q ∈ edgeLimit z) : compact f q = 0 := by
  rcases le_total 0 (Y q) with hs|hs
  · apply halfEdge.stationary h hc hn _ ⟨hq,hs⟩
    exact fun _ hq _ hp hq' hp' => hu _ hq.1 _ hp.1 hq' hp' (mul_nonneg hp.2 hq.2)
  apply halfEdge.stationary h (Y:=fun p => -Y p) hc.neg (fun p hp => neg_ne_zero.mpr (hn p hp)) _
    ⟨hq,neg_nonneg.mpr hs⟩
  exact fun _ hq _ hp hq' hp' => hu _ hq.1 _ hp.1 hq' hp' (mul_nonneg_of_nonpos_of_nonpos
    (neg_nonneg.mp hp.2) (neg_nonneg.mp hq.2))

structure Horizon (f g : Coeff) (K : Set Plane) (Y : Plane → ℝ) : Prop where
  cont : Continuous Y
  axis : ∀ v ≠ 0, Y v = 0 → reaches K v
  strict : ∀ v, ang f v = 0 → Y v ≠ 0 → 0 < wedge (hom g v 0) (hom f v 0)
  unique : ∀ v w, Affine.sq v = 1 → Affine.sq w = 1 → ang f v = 0 → ang f w = 0 →
    radial f (v,0) < 0 → radial f (w,0) < 0 → 0 < Y v*Y w → v = w

theorem Spiral.inside (h : Spiral g K) {Y : Plane → ℝ} (hY : Horizon f g K Y) (hz : Trajectory f z)
    (hw : 0 < (z 0).2) (hi : ∀ᶠ t in atTop, affine (z t) ∈ inner K) : ∀ p ∈ omega z, 0 < p.2 := by
  have hn {p : Space} (hp : p ∈ edgeLimit z) : Affine.sq p.1 = 1 ∧ Y p.1 ≠ 0 ∧ 0 ≤ ang g p.1 := by
    obtain ⟨v,t⟩ := p
    have ht : t = 0 := hp.2
    subst t
    have hu : Affine.sq v = 1 := by simpa [Affine.sq] using (in_disk hz.solution hp.1).1
    have hv : v ≠ 0 := by intro h; simp [h,Affine.sq] at hu
    have he := h.escapes hz hw hi hp.1
    exact ⟨hu,fun h' => he (hY.axis v hv h'),(h.covers v hv).resolve_left he⟩
  have hl {p : Space} (hp : p ∈ edgeLimit z) (hv : compact f p = 0) :
      ang f p.1 = 0 ∧ radial f p < 0 := by
    obtain ⟨v,t⟩ := p
    have ht : t = 0 := hp.2
    subst t
    have ha := angular_zero hv
    have hs := hY.strict v ha (hn hp).2.1
    have he : hom f v 0 = radial f (v,0) • v := by
      exact Prod.ext (sub_eq_zero.mp (congrArg (fun q : Space => q.1.1) hv))
        (sub_eq_zero.mp (congrArg (fun q : Space => q.1.2) hv))
    rw [he,wedge_scale₂,wedge_flip] at hs
    exact ⟨ha,neg_of_mul_pos_left hs (neg_nonpos.mpr (hn hp).2.2)⟩
  apply edgeLimit.excluded hz hw
  intro q hq
  apply (hl hq ?_).2
  apply edgeLimit.split hz (hY.cont.comp continuous_fst) (fun _ hp => (hn hp).2.1) _ hq
  intro q hq p hp hq' hp' he
  obtain ⟨a,s⟩ := p
  obtain ⟨b,t⟩ := q
  have hs : s = 0 := hp.2
  have ht : t = 0 := hq.2
  subst t; subst s
  obtain ⟨h₁,h₂,_⟩ := hn hp
  obtain ⟨h₃,h₄,_⟩ := hn hq
  obtain ⟨ha,ha'⟩ := hl hp hp'
  obtain ⟨hb,hb'⟩ := hl hq hq'
  exact Prod.ext (hY.unique a b h₁ h₃ ha hb ha' hb' (he.lt_of_ne' (mul_ne_zero h₂ h₄))).symm rfl

end Chambers.Wheel
