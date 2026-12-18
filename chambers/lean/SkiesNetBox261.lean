import SkiesFactor261

/-! A circuit about the western mark stays on the closed
inner side of the second secant. An arc which crossed it
could not converge to its terminal saddle. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Trine.Data.Roots
open Chambers.Affine Wheel Skies
variable {w : Data} (h : w.Roots) {N : Network w.f} {p q : Space} {x : Plane}
include h

theorem finite_net (hz : N.Pivot w.p) : N.Interior := by
  have hs : Ribbon w.f w.p N.support := .inr ⟨_,hz,rfl⟩
  exact fun _ hq => (div_pos_iff_of_pos_right (h.rot₁ hs hq)).mp (h.posB.trans_le (h.floor hs hq))

theorem knot_id (hq : q∈N.knots) (hw : 0<q.2) : affine q=w.s := by
  obtain ⟨_,hz,hd|hd⟩ := N.isSaddle hq
  · rcases h.every_zero (finite_zero hw.ne' hz).2 with he|he|he|he
    · rw [he] at hd;exact (h.marked.1.2.not_gt hd.2).elim
    · rw [he] at hd;exact (h.marked.2.1.2.not_gt hd.2).elim
    · rw [he] at hd;exact (h.marked.2.2.2.not_gt hd.2).elim
    exact he
  exact (hw.ne' hd.1).elim

theorem finite_arc (hz : N.Pivot w.p) {z : ℝ→Space} (he : N.Track p q z) (t : ℝ) :
    0<(affine (z t)).2 ∧ (affine (z t)).2<1/w.B ∧ w.splitLine (affine (z t))<0 := by
  have hs : Ribbon w.f w.p N.support := .inr ⟨_,hz,rfl⟩
  have hi := h.finite_net hz
  have hw (u : ℝ) := hi _ (N.track_mem he u)
  let x := affine ∘ z
  have hy (u : ℝ) : 0<(x u).2 ∧ (x u).2<1/w.B := by
    have ha := h.rot₁ hs (N.track_mem he u)
    have hh := neg_lt_neg_iff.mp (h.strict hs he.orbit (N.track_mem he) u)
    exact ⟨div_pos ha (hw u),(div_lt_div_iff₀ (hw u) h.posB).mpr
      (by linarith only [(lt_div_iff₀ ha).mp hh])⟩
  refine ⟨(hy _).1,(hy _).2,?_⟩
  let L := w.splitLine ∘ x
  have hp := h.upper_phase hs
  have hd (u : ℝ) : HasDerivAt L ((z u).2*w.deltaL (x u)) u :=
    h.derivL (he.orbit.affine_rate (hw u).ne')
  have hc : Continuous L := continuous_iff_continuousAt.mpr fun u=>(hd u).continuousAt
  have hq := hi _ (N.knot_mem he.right)
  have ha : ContinuousAt affine q := by unfold affine;fun_prop (disch := exact hq.ne')
  have hj : Tendsto x atTop (𝓝 w.s) := (h.knot_id he.right hq) ▸ ha.tendsto.comp he.stop
  have hlim : Tendsto L atTop (𝓝 0) := h.splitS ▸ (w.cSplit.tendsto _).comp hj
  have hb := ((w.cBridge.tendsto _).comp hj).eventually (lt_mem_nhds h.bridgeS)
  by_contra! ht
  have hstay (u : ℝ) (hu : t<u) : 0<L u :=
    Ribbon.rise hc (fun v hv=>(hd v).deriv.symm ▸ mul_pos (hw v) (h.rising hp (hy v).2 hv)) hu ht
  obtain ⟨s,hS⟩ := eventually_atTop.mp (hb.and (eventually_gt_atTop t))
  have hh (u : ℝ) (hu : s≤u) : 0<deriv L u := by
    rw [(hd u).deriv]
    apply mul_pos (hw u)
    have hv := hstay _ (hS u hu).2
    have he := (lt_div_iff₀ h.posB).mp (hy u).2
    unfold deltaL;rw [w.flowQ]
    exact add_pos (mul_pos (mul_pos h.posK (hS u hu).1) hv)
      (mul_pos hp (add_pos (mul_pos hv (hy u).1)
        (mul_pos (by linarith only [he]) (h.belowC (hy u).2.le))))
  have hm : MonotoneOn L (Ici s) :=
    monotoneOn_of_deriv_nonneg (convex_Ici s) hc.continuousOn
      (fun u _=>(hd u).differentiableAt.differentiableWithinAt)
      (fun u hu=>(hh u (interior_subset hu)).le)
  have ht : L s≤0 := ge_of_tendsto hlim ((eventually_ge_atTop s).mono fun v hv=>hm (mem_Ici.mpr le_rfl) hv hv)
  exact (hstay _ (hS s le_rfl).2).not_ge ht

theorem net_side (hz : N.Pivot w.p) (hq : q∈N.support) :
    0<(affine q).2 ∧ (affine q).2≤1/w.B ∧ w.splitLine (affine q)≤0 := by
  rcases hq with hq|⟨_,_,_,he,t,rfl⟩
  · rw [h.knot_id hq (h.finite_net hz _ (N.knot_mem hq)),h.splitS,w.seat]
    exact ⟨one_div_pos.mpr h.posB,le_rfl,le_rfl⟩
  obtain ⟨a,b,c⟩ := h.finite_arc hz he t
  exact ⟨a,b.le,c.le⟩

theorem net_box (hz : N.Pivot w.p) (hx : x∈Binest.Disk w.p (affine '' N.support)) :
    0<x.2 ∧ x.2≤1/w.B ∧ w.splitLine x≤0 := by
  obtain ⟨_,⟨q,hq,rfl⟩,r,hr,rfl⟩ := hx
  obtain ⟨a,b,c⟩ := h.net_side hz hq
  have hp : w.p.2=1/w.A := congrArg Prod.snd w.pole
  have hh := sub_nonneg.mpr hr.2
  rw [second_mix,split_mix,hp]
  refine ⟨Drift.Good.mix (one_div_pos.mpr h.posA) a hr,?_,
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos hh h.splitP.le) (mul_nonpos_of_nonneg_of_nonpos hr.1 c)⟩
  linarith only [mul_le_mul_of_nonneg_left (one_div_lt_one_div_of_lt h.posB h.hA).le hh,
    mul_le_mul_of_nonneg_left b hr.1]

end Chambers.Trine.Data.Roots