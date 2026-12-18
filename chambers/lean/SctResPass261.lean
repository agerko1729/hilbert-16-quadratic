import SctCutBalance261

/-! A whole regular neighborhood of the trace-zero
    simultaneous collision admits the clean-flux
    test. The same is true on every sufficiently
    close approach with positive saddle trace. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Cut
open Dulac (V)
variable {P : Base} {r : ℝ}

theorem Far.cover (h : Far P r) :
    ∃ δ∈Ioo (0:ℝ) 1,∀ p∈Metric.closedBall (0:Plane) 1,feasible P p → δ<V (lowLine P r 0) p := by
  have hv : ∀ᶠ δ in 𝓝 (0:ℝ),∀ p∈Metric.closedBall (0:Plane) 1,feasible P p → δ<V (lowLine P r 0) p := by
    apply (isCompact_closedBall ..).eventually_forall_of_forall_eventually
    intro p _
    by_cases he : feasible P p
    · have hx : 0<V (lowLine P r 0) p := (value_low P r p).symm ▸ (h.sector he).2
      have hc : IsOpen {x : ℝ×Plane | x.1<V (lowLine P r 0) x.2} :=
        isOpen_lt continuous_fst ((smoothV _).continuous.comp continuous_snd)
      filter_upwards [hc.eventually_mem hx] with q hq _
      exact hq
    have hc : IsClosed {x : ℝ×Plane | feasible P x.2} := closedFeasible.preimage (continuous_const.prodMk continuous_snd)
    filter_upwards [hc.isOpen_compl.eventually_mem he] with q hq hu
    exact (hq hu).elim
  exact ((show ∀ᶠ δ in 𝓝[>] (0:ℝ),δ∈Ioo 0 1 from Ioo_mem_nhdsGT zero_lt_one).and (hv.filter_mono nhdsWithin_le_nhds)).exists

theorem Far.pleasant (h : Far P r) (hb : P.d=0) :
    ∃ e δ w,1<e ∧ 0<δ ∧ δ≤1 ∧ pleasant P e δ w := by
  obtain ⟨δ,⟨hd,hk⟩,hf⟩:=h.cover
  obtain ⟨cx,cy,ca⟩:=h.contA hd
  have he : ∀ᶠ s in 𝓝 (0:ℝ),∀ a∈board,feasible P a.1 → 0<s →
      δ<V (lowLine P r s) a.1 ∧ 0<allAmount P r δ (s,a) := by
    apply compact_board.eventually_forall_of_forall_eventually
    rintro ⟨p,q⟩ ⟨hp,hq⟩
    by_cases hu : feasible P p
    swap
    · have hc : IsClosed {x : ℝ×(Plane×Plane) | feasible P x.2.1} :=
        closedFeasible.preimage (continuous_const.prodMk continuous_snd.fst)
      filter_upwards [hc.isOpen_compl.eventually_mem hu] with x hx hh
      exact (hx hh).elim
    have hL : Continuous (lowLine P r) := by unfold lowLine Cut.ramp;fun_prop
    have hc : Continuous (fun x : ℝ×(Plane×Plane) => V (lowLine P r x.1) x.2.1) :=
      contV.comp ((hL.comp continuous_fst).prodMk continuous_snd.fst)
    have hv := hf p hp hu
    have hh : ∀ᶠ x in 𝓝 ((0:ℝ),p,q),δ<V (lowLine P r x.1) x.2.1 := hc.continuousAt.eventually_const_lt hv
    have hy:=h.ySign hb hu hd hk.le hv q
    rcases eq_or_ne (cross P r q).2 0 with hx|hx
    · have hx:=h.xSign hu hd hk.le hv (sphere_ne hq) hx
      filter_upwards [hh,cx.continuousAt.eventually_const_lt hx,cy.continuousAt.eventually_const_lt hy] with x hx h₁ h₂ _ hs
      exact ⟨hx,add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) h₂.le) (mul_pos hs h₁)⟩
    have hg : 0<allAmount P r δ (0,p,q) := by
      unfold allAmount;rw [zero_mul,add_zero]
      exact mul_pos (sq_pos_of_ne_zero hx) hy
    filter_upwards [hh,ca.continuousAt.eventually_const_lt hg] with x hx hy _ _
    exact ⟨hx,hy⟩
  obtain ⟨s,hs,he⟩:=((eventually_mem_nhdsWithin (s:=Ioi (0:ℝ))).and (he.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨expon P r,δ,topLine P r s,h.scores.2.1,hd,hk.le,?_⟩
  rintro ⟨p,q⟩ hp hu
  rw [h.scale,h.split hd]
  exact he _ hp hu hs

theorem Far.near (h : Far P r) (hd : P.d=0) : ∀ᶠ T in 𝓝 P,ready T := by
  have hh : Continuous Base.h := by unfold Base.h;fun_prop
  have he : Continuous Base.d := by unfold Base.d;fun_prop
  obtain ⟨e,δ,w,hr,hv,hq,hp⟩:=h.pleasant hd
  have ht : 0<P.h := h.positive.trans_lt h.d
  have hf : P.first<0 := by
    unfold Base.first SecWeak.ell;rw [hd,mul_zero,zero_sub,neg_neg_iff_pos]
    have hb : 0<P.b := h.b.symm ▸ mul_pos (zero_lt_one.trans h.a) (pow_pos h.pos _)
    exact mul_pos (by linarith only [h.a,hb]) ht
  exact (hh.continuousAt.eventually_const_lt ht).and (((isOpen_lt he hh).eventually_mem h.d).and
    ((Base.cont_first.continuousAt.eventually_lt_const hf).and (hp.clean hr hv hq)))
end Chambers.Sct.Cut

namespace Chambers.SecWeak.Contact.Motion
open Sct.Cut
theorem Collision.matched {m : Motion} {s : ℝ} {f : Coeff}
    (h : m.Collision s) (hd : m.D (-s)=0) (hf : ∀ t∈Ico 0 s,(m.edge t).Raised f) : Sct.Base.negativeAccess f := by
  rcases lt_or_ge (m.B (-s)-m.D (-s)*m.tilt s) 1 with he|he
  swap;exact h.large he hf
  have ha := (h.far he).near hd
  have hc : Continuous (fun t:ℝ=>nudge (m.edge s) t t) := by unfold nudge;fun_prop
  have ht := hc.tendsto 0
  rw [nudge_zero] at ht
  obtain ⟨k,hk,h₂,h₁⟩:=((eventually_mem_nhdsWithin (s:=Ioi (0:ℝ))).and
    ((h.junction ha hf).and ((ht.eventually ha).filter_mono nhdsWithin_le_nhds))).exists
  exact (h.wall (right_mem_Icc.mpr h.hits.1.le)).pass_tail hk hk h₁ hd h₂
end Chambers.SecWeak.Contact.Motion
