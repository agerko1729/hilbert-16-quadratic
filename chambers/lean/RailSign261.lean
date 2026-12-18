import RailMap261

/-! On a directed rim around either source the residual linear
factor of the first component is nonnegative. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Wheel.Rail
open Chambers.Affine
variable {g : Coeff} {K : Set Plane} {p q : Plane}
    (r : Rail g) (h : Guard g K)
    (hs : ∀ p ∈ rim K, vel g p = 0 → det g p < 0)
include h hs

theorem moving (hp : p ∈ rim K) (hl : r.L p < 0) :
    0 < spin g p ∧ localArc g (rim K) p := by
  have hm : vel g p ≠ 0 := fun he => hl.ne (r.knots _ he (hs _ hp he))
  exact ⟨(h.moving hp).resolve_right hm,h.rim_through hp hm⟩

theorem left (hp : p ∈ rim K) (hl : r.L p < 0) : p.1 < 0 := by
  by_contra! hx
  let T := rim K ∩ {q | 0 ≤ q.1}
  have hc : IsCompact T := h.compact_rim.inter_right (isClosed_le continuous_const continuous_fst)
  have hp' : p ∈ T := ⟨hp,hx⟩
  obtain ⟨u,hu,he⟩ := hc.exists_isMinOn ⟨p,hp'⟩ r.contL.continuousOn
  have hlt := (he hp').trans_lt hl
  obtain ⟨hm,harc⟩ := r.moving h hs hu.1 hlt
  have hx' : 0 < u.1 := hu.2.lt_of_ne' (left_ne_zero_of_mul (r.Xsign hm hlt.le).ne')
  obtain ⟨v,hv,hy,ha,_⟩ := r.improve harc ((isOpen_lt continuous_const continuous_fst).mem_nhds hx') r.m
  change 0 < v.1 at hy
  exact (ha (r.Usign hm hlt hu.2)).not_ge (he ⟨hv,show 0 ≤ v.1 from hy.le⟩)

theorem falls (hp : p ∈ rim K) (hl : r.L p < 0) : r.V p < 0 :=
  neg_of_mul_pos_right (r.Xsign (r.moving h hs hp hl).1 hl.le) (r.left h hs hp hl).le

theorem below (hp : p ∈ rim K) (hl : r.L p < 0) : r.S p < 0 := by
  by_contra! hy
  let T := rim K ∩ {q | r.L q ≤ r.L p}
  have hc : IsCompact T := h.compact_rim.inter_right (isClosed_le r.contL continuous_const)
  have hp' : p ∈ T := ⟨hp,show r.L p ≤ r.L p from le_rfl⟩
  obtain ⟨u,hu,he⟩ := hc.exists_isMaxOn ⟨p,hp'⟩ r.contS.continuousOn
  have hlt := hu.2.trans_lt hl
  have hh := hy.trans (he hp')
  have hu' : -r.m*r.m*r.V u > 0 := by
    rw [neg_mul,neg_mul]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (mul_self_pos.mpr r.skew) (r.falls h hs hu.1 hlt))
  have hk := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg r.scale.le hh) hlt.le
  have hr : -r.m*r.U u < 0 := by
    unfold Rail.U; rw [r.field]; unfold V at hu'; unfold L S at hk; linarith only [hu',hk]
  obtain ⟨v,hv,_,ha,hb,_⟩ := r.improve (r.moving h hs hu.1 hlt).2 univ_mem (-r.m)
  exact (hb hu').not_ge (he ⟨hv,(ha hr).le.trans hu.2⟩)

def bad (r : Rail g) (K : Set Plane) := rim K ∩ {p | r.L p < 0}

omit hs in
theorem ascent (hp : p ∈ rim K) (hl : r.L p ≤ 0) (hv : r.V p ≤ 0)
    (hm : vel g p ≠ 0) : ∃ q ∈ r.bad K, r.W p < r.W q := by
  have ha := (h.moving hp).resolve_right hm
  obtain ⟨z,he,hz,hd⟩ := step (h.rim_through hp hm) (-r.m)
  have ht := steps_up (r.dW he hl hd) (congrArg r.W he)
    (div_pos (mul_pos (mul_pos r.width (sq_pos_of_ne_zero r.skew)) ha) (sq_pos_of_pos (r.den hl)))
  have hu : ∀ᶠ t in 𝓝[>] (0:ℝ), r.L (z t) < 0 := by
    rcases hl.lt_or_eq with hh|hh
    · exact (hd.continuousAt.eventually
        ((isOpen_lt r.contL continuous_const).mem_nhds (he.symm ▸ hh))).filter_mono nhdsWithin_le_nhds
    have hv := hv.lt_of_ne (right_ne_zero_of_mul (r.Xsign ha hl).ne')
    have h1 : (vel g p).1 = 0 := by rw [r.field,show p.1+r.b-r.m*p.2 = 0 from hh,mul_zero]
    have hn := mul_neg_of_pos_of_neg (mul_self_pos.mpr r.skew) hv
    exact steps_down (r.dL hd) ((congrArg r.L he).trans hh)
      (by unfold Rail.U; rw [h1]; unfold V at hn; linarith only [hn])
  obtain ⟨t,ht,hu⟩ := (ht.and hu).exists
  exact ⟨z t,⟨hz _,hu⟩,ht⟩

theorem clear (hp : p ∈ r.bad K) : r.V (r.line (r.W p)) < 0 := by
  obtain ⟨s,hs',he⟩ := r.projected hp.2
  have hh : 0 < spin g (r.line (r.W p)) := by
    rw [he]; exact h.toRotor.inner (h.nonzero hp.1.1) (h.nonneg hp.1) hs'
  have hx : (r.line (r.W p)).1 < 0 := by
    rw [he]; exact mul_neg_of_pos_of_neg hs'.1 (r.left h hs hp.1 hp.2)
  exact neg_of_mul_pos_right (r.Xsign hh (r.lineL _).le) hx.le

theorem nonneg (hp : p ∈ rim K) : 0 ≤ r.L p := by
  by_contra! hl
  let T := closure (r.bad K)
  have hT : T ⊆ rim K ∩ {q | r.L q ≤ 0 ∧ r.S q ≤ 0 ∧ r.V q ≤ 0} := by
    have hc : Continuous r.V := by unfold V vel hom; fun_prop
    refine closure_minimal ?_ (h.compact_rim.isClosed.inter ((isClosed_le r.contL continuous_const).inter
      ((isClosed_le r.contS continuous_const).inter (isClosed_le hc continuous_const))))
    intro q hq
    exact ⟨hq.1,hq.2.le,(r.below h hs hq.1 hq.2).le,(r.falls h hs hq.1 hq.2).le⟩
  have hc : IsCompact T := h.compact_rim.of_isClosed_subset isClosed_closure (fun _ hq => (hT hq).1)
  have hp' : p ∈ r.bad K := ⟨hp,hl⟩
  have hn : T.Nonempty := ⟨p,subset_closure hp'⟩
  have hc' : ContinuousOn r.W T := fun p hp => (r.contW (hT hp).2.1).continuousWithinAt
  obtain ⟨u,hu,he⟩ := hc.exists_isMaxOn hn hc'
  obtain ⟨hu',ha,hb,hd⟩ := hT hu
  have hkn : vel g u = 0 := by
    by_contra hm
    obtain ⟨q,hq,hh⟩ := r.ascent h hu' ha hd hm
    exact hh.not_ge (he (subset_closure hq))
  have hs' := hs u hu' hkn
  have he' : r.L u = 0 := r.knots _ hkn hs'
  have hg := r.lower he' hkn hs' hb
  rw [←r.Wline he'] at hg
  have hv := (r.contW ha).eventually hg
  obtain ⟨v,hv,hv'⟩ := mem_closure_iff_nhds.mp hu _ hv
  have hm := spin_move (r.moving h hs hv'.1 hv'.2).1
  obtain ⟨q,hq,hh⟩ := r.ascent h hv'.1 hv'.2.le (r.falls h hs hv'.1 hv'.2).le hm
  exact (r.clear h hs hv').not_gt (hv (hh.trans_le (he (subset_closure hq))))

end Chambers.Wheel.Rail
