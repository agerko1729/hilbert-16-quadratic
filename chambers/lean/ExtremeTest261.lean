import ExtremeCut261
import TwoSides261

/-! Algebraic data for the projective divergence test. -/
open Set
noncomputable section
namespace Chambers.Extreme
variable {p : Params} {m : Plane} {q : Profile} {w l : ℝ}

def point (x : ℝ) : Plane := (x,-1/x)

theorem solve {a : Plane} (h : vel (form p) a = 0) :
    ∃ x, R p x = 0 ∧ a = point x := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp [vel,hom,form] at hx hy
  have hn : a.1 ≠ 0 := by intro he; rw [he] at hy; linarith
  have he : a.2 = -1/a.1 := (eq_div_iff hn).mpr (by linarith)
  refine ⟨a.1,?_,Prod.ext rfl he⟩
  unfold R
  rw [he] at hx
  field_simp at hx
  linear_combination hx

theorem bound (hw : 0 < w) {u v a b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : 0 ≤ a) (hb : 0 < b)
    (he : ∀ x, T p x + l*x*R p x = -(x-w)^2*(u*x^3+v*x^2+a*x+b)) :
    Bound p (point w) l := by
  have hp (x : ℝ) (hx : 0 ≤ x) : 0 < u*x^3+v*x^2+a*x+b := by positivity
  refine ⟨div_neg_of_neg_of_pos (by norm_num) hw,fun x hx => ?_,fun x hx hn => ?_⟩
  · rw [he]; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (hp x hx).le
  have he' : (chart (point w,1)).2 = w := by simp [chart,point,neg_div]
  rw [he'] at hn
  rw [he]; exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)))
    (hp x hx.le)

structure Test (p : Params) (w l : ℝ) (q : Profile) : Prop where
  positive : 0 < det (form p) (point w)
  zero : vel (form p) (point w) = 0
  trace : tr (form p) (point w) = 0
  axis : 0 < (Affine.jac (form p) (point w)).2.1
  weak : Hopf.first (form p) (point w) < 0
  hi : ¬badInfinity (form p)
  ht : Bound p (point w) l
  table : ∃ S P N : Set Plane,
    (∀ a, vel (form p) a = 0 → a = point w ∨ a ∈ S ∨ a ∈ P ∨ a ∈ N) ∧
    (∀ a ∈ S, vel (form p) a = 0 ∧ det (form p) a < 0) ∧
    (∀ a ∈ P, vel (form p) a = 0 ∧ 0 < det (form p) a ∧ 0 < tr (form p) a ∧
      4*det (form p) a ≤ tr (form p) a^2) ∧
    (∀ a ∈ N, vel (form p) a = 0 ∧ 0 < det (form p) a ∧ tr (form p) a < 0 ∧
      4*det (form p) a ≤ tr (form p) a^2) ∧
    (angularTag (form p),S.ncard,P.ncard+1,N.ncard) = q

theorem Test.clean (h : Test p w l q) : Hopf.Clean (form p) (point w) := by
  obtain ⟨S,P,N,he,hs,hp,hn,_⟩ := h.table
  have hv : SimpleZeros (form p) := by
    intro a ha
    rcases he a ha with rfl|hh|hh|hh
    · exact h.positive.ne'
    · exact (hs a hh).2.ne
    · exact (hp a hh).2.1.ne'
    · exact (hn a hh).2.1.ne'
  have ho : only p (point w) := by
    intro a ha hj
    rcases he a ha with he'|hh|hh|hh
    · exact he'
    · linarith only [hj,(hs a hh).2,sq_nonneg (tr (form p) a)]
    · exact (hj.not_ge (hp a hh).2.2.2).elim
    · exact (hj.not_ge (hn a hh).2.2.2).elim
  exact ⟨h.zero,h.positive,h.trace,hv,h.hi,h.ht.no_circuit ho h.hi hv,
    fun _ _ hz => h.ht.no_orbit ho hz,fun a ha hd ht => ho a ha (by rw [ht]; linarith)⟩

theorem Test.lifted (h : Test p w l q) : Hopf.lifted (form p) = q := by
  obtain ⟨S,P,N,he,hs,hp,hn,hq⟩ := h.table
  have hs' : Zeros.saddles (form p) = S := by
    ext a
    refine ⟨?_,hs a⟩
    rintro ⟨ha,hd⟩
    rcases he a ha with rfl|hh|hh|hh
    · exact (hd.not_gt h.positive).elim
    · exact hh
    · exact (hd.not_gt (hp a hh).2.1).elim
    · exact (hd.not_gt (hn a hh).2.1).elim
  have hp' : Zeros.sources (form p) = P := by
    ext a
    refine ⟨?_,fun hh => ⟨(hp a hh).1,(hp a hh).2.1,(hp a hh).2.2.1⟩⟩
    rintro ⟨ha,hd,ht⟩
    rcases he a ha with rfl|hh|hh|hh
    · exact (ht.ne' h.trace).elim
    · exact (hd.not_gt (hs a hh).2).elim
    · exact hh
    · exact (ht.not_gt (hn a hh).2.2.1).elim
  have hn' : Zeros.sinks (form p) = N := by
    ext a
    refine ⟨?_,fun hh => ⟨(hn a hh).1,(hn a hh).2.1,(hn a hh).2.2.1⟩⟩
    rintro ⟨ha,hd,ht⟩
    rcases he a ha with rfl|hh|hh|hh
    · exact (ht.ne h.trace).elim
    · exact (hd.not_gt (hs a hh).2).elim
    · exact (ht.not_gt (hp a hh).2.2.1).elim
    · exact hh
  rw [Hopf.lifted,hs',hp',hn',hq]

theorem Test.both (h : Test p w l q) :
    Double.newborn q ∧ Double.vacant (Double.attracting q) := by
  rw [←h.lifted]
  exact h.clean.both (Hopf.cubic h.zero h.trace h.positive h.weak.ne) h.weak h.axis

end Chambers.Extreme
