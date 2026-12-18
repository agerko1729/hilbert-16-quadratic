import SctBendJet261
import SctBendPeg261

/-! The cubic comparison is strict away from the
    double vertex's horizontal axis. A small positive
    perturbation gives strictness there too. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Bend.Data
open Cut (Far)
variable {m : Data} {z : ℝ} {p : Plane}

theorem Fit.cones (h : m.Fit z) (hp : Cut.feasible (m.sec z) p) :
    0<L (m.frame p) ∧ 0<m.pole (m.frame p) ∧ 0≤m.chord (m.frame p) ∧
    (p≠(1,0) → 0<m.chord (m.frame p)) := by
  obtain ⟨ha,hb⟩:=h.2.1.sector hp
  rw [h.1.cross] at ha hb
  rw [(h.1.loaded z).2.2.2.1] at hb
  have hc:=h.2.1.chord p;rw [h.1.cross,(h.1.loaded z).2.2.1] at hc
  obtain ⟨hl,hu⟩:=h.2.1.between
  refine ⟨ha,hb,?_,fun hn=>?_⟩ <;> unfold chord L
  · linarith only [hc,hp.1.weak hl hu]
  linarith only [hc,hp.1.strict hn hl hu]

theorem Fit.mark (h : m.Fit z) (hp : Cut.feasible (m.sec z) p) (hn : p≠0) :
    m.denom (m.frame p)≠0 ∧ 0≤m.main (m.frame p) ∧
    (p≠(1,0) → 0<m.main (m.frame p) ∨ 0<m.extra (m.frame p)) := by
  let x:=m.frame p
  obtain ⟨ha,hb,hg,he⟩:=h.cones hp
  have ht : 0<L x+m.η*m.D*x.2 := by
    unfold pole at hb
    linarith only [mul_pos h.2.2.2.1 hb,mul_pos (sub_pos.mpr h.2.2.2.2) ha]
  change m.denom x≠0 ∧ 0≤m.main x ∧ (p≠(1,0) → 0<m.main x ∨ 0<m.extra x)
  rcases eq_or_ne x.2 0 with hy|hy
  · have hx : x.1≠0 := by
      have he:=h.2.1.cross_ne hn
      rw [h.1.cross] at he
      exact fun e=>he (Prod.ext e hy)
    have hq : m.Q x≠0 := by rw [Q,hy];simpa using mul_ne_zero hx hb.ne'
    exact ⟨by unfold denom;positivity,by simp [main,hy],fun _=>.inr (by simp [extra,hy,sq_pos_of_ne_zero hq])⟩
  have hx : 0<m.amp*x.2^2 := mul_pos h.2.2.1 (sq_pos_of_ne_zero hy)
  exact ⟨by unfold denom;positivity,mul_nonneg (mul_nonneg hx.le hg) ht.le,
    fun hp=>.inl (mul_pos (mul_pos hx (he hp)) ht)⟩

def edge (m : Data) (p : Plane) := m.unframe ((m.frame p).2,0)
theorem motion_eq (m : Data) (e : ℝ) : m.motion e=m.motion 0+e • m.edge := by
  funext p
  ext <;> simp [motion,edge,jet,unframe] <;>ring

theorem continuous_motion (m : Data) (p : Plane) : Continuous (fun e=>m.motion e p) := by
  unfold motion jet unframe;fun_prop

theorem cReact (h : m.denom (m.frame p)≠0) (P E : Base) :
    ContinuousAt (fun q : ℝ×Plane=>Cut.reaction P (m.motion q.1) (Cut.stage E) q.2) (0,p) := by
  have hd:=m.motion_smooth 0 h
  have hh : ContDiff ℝ 1 m.edge:= by unfold edge frame unframe;fun_prop
  have hV : ContinuousAt (fun q : ℝ×Plane=>m.motion q.1 q.2) (0,p) := by
    have he : (fun q : ℝ×Plane=>m.motion q.1 q.2) = fun q=>m.motion 0 q.2+q.1 • m.edge q.2 :=
      funext fun q=>congrFun (motion_eq m q.1) q.2
    rw [he]
    exact (hd.continuousAt.comp (f:=Prod.snd) (x:=((0:ℝ),p)) continuousAt_snd).add
      (continuousAt_fst.smul (hh.continuous.comp continuous_snd).continuousAt)
  have hJ : ContinuousAt (fun q : ℝ×Plane=> fderiv ℝ (m.motion q.1) q.2) (0,p) := by
    have hc : ContinuousAt (fun q : ℝ×Plane=> fderiv ℝ (m.motion 0) q.2+q.1 • fderiv ℝ m.edge q.2) (0,p) :=
      ((hd.continuousAt_fderiv one_ne_zero).comp (f:=Prod.snd) (x:=((0:ℝ),p)) continuousAt_snd).add
        (continuousAt_fst.smul ((hh.continuous_fderiv one_ne_zero).comp continuous_snd).continuousAt)
    apply hc.congr_of_eventuallyEq
    filter_upwards [(continuous_snd.tendsto ((0:ℝ),p)).eventually (hd.eventually (by simp))] with q hq
    rw [motion_eq m q.1]
    exact ((hq.differentiableAt one_ne_zero).hasFDerivAt.add
      ((hh.differentiable one_ne_zero q.2).hasFDerivAt.const_smul q.1)).fderiv
  simp only [Cut.stage_reaction]
  have hl : Continuous (fun u : Plane×Plane=>Lyap.homD P.W (u.1,1) (u.2,0)):= by unfold Lyap.homD;fun_prop
  have hc : Continuous (fun q : ℝ×Plane=>Cut.changeAt E q.2):=by unfold Cut.changeAt vel hom;fun_prop
  have hf : Continuous (fun q : ℝ×Plane=>vel P.W q.2):=by unfold vel hom;fun_prop
  have hv:=hl.continuousAt.comp (continuousAt_snd.prodMk hV)
  exact (hc.continuousAt.sub hv).add (hJ.clm_apply hf.continuousAt)

theorem Fit.checked (h : m.Fit z) (y : ℝ) (hp : Cut.feasible (m.sec z) p) (hn : p≠0) :
    ∀ᶠ q : ℝ×Plane in 𝓝 (0,p),0<q.1 → Cut.feasible (m.sec z) q.2 → q.2≠0 →
      Cut.checked (m.sec z) (m.back y) (m.motion q.1) q.2 := by
  have hx := h.mark hp hn
  rcases eq_or_ne p (1,0) with rfl|hf
  · have ht : Cut.complete (m.sec z) (1,0) (Cut.reaction (m.sec z) (m.motion 0) (Cut.stage (m.back y)) (1,0)) := by
      rw [Cut.peg_reaction];exact h.vertical.corner (zero_lt_one.trans h.2.1.a)
    have hc : ContinuousAt (fun q : ℝ×Plane=>(m.sec z,q.2,Cut.reaction (m.sec z) (m.motion q.1) (Cut.stage (m.back y)) q.2)) (0,(1,0)) :=
      continuousAt_const.prodMk (continuousAt_snd.prodMk (cReact hx.1 ..))
    filter_upwards [hc.tendsto.eventually (Cut.open_complete.eventually_mem ht)] with q hq _ hp hn
    exact ⟨m.motion_smooth _ (h.mark hp hn).1,hq⟩
  let g := fun q : ℝ×Plane=>m.main (m.frame q.2)+q.1*m.extra (m.frame q.2)
  have hy : ∀ᶠ q in 𝓝 ((0:ℝ),p),0<q.1 → Cut.feasible (m.sec z) q.2 → q.2≠0 → 0<g q := by
    rcases hx.2.2 hf with ha|ha
    · have hc : Continuous g := by unfold g main extra W DQ T Q pole chord L frame;fun_prop
      have hi : 0<g (0,p) := by simpa [g] using ha
      filter_upwards [hc.continuousAt.eventually_const_lt hi] with q hq _ _ _
      exact hq
    have hc : Continuous (fun q : ℝ×Plane=>m.extra (m.frame q.2)) := by unfold extra W DQ T Q pole chord L frame;fun_prop
    filter_upwards [hc.continuousAt.eventually_const_lt ha] with q hq he hv hn
    exact add_pos_of_nonneg_of_pos (h.mark hv hn).2.1 (mul_pos he hq)
  filter_upwards [hy] with q hy he hv hn
  have hb:=(h.mark hv hn).1
  refine ⟨m.motion_smooth _ hb,.inl ?_⟩
  apply pos_of_mul_pos_right _ (show 0≤m.c^2*(1+m.r^2) by positivity)
  rw [h.1.component _ hb]
  exact hy he hv hn

theorem Fit.robust (h : m.Fit z) (y : ℝ) : Cut.robust (m.sec z) (m.back y) := by
  have hv : (m.sec z).first<0 := by
    rw [h.1.first]
    have ht:=h.1.pos
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (pow_pos ht _)) (by positivity)) h.2.2.1
  apply Cut.of_jets hv
  intro δ hd
  have he : ∀ᶠ e in 𝓝 (0:ℝ),∀ p∈Cut.validRim (m.sec z) δ,
      0<e → Cut.feasible (m.sec z) p → p≠0 → Cut.checked (m.sec z) (m.back y) (m.motion e) p := by
    apply Cut.validRim_compact.eventually_forall_of_forall_eventually
    intro p hp;exact h.checked y hp.1 (norm_pos_iff.mp (hd.trans_le hp.2.2))
  have hc : Continuous (fun e=>(m.sec z,m.motion e (1,0))) := continuous_const.prodMk (m.continuous_motion _)
  have hh := (hc.tendsto 0).eventually (Cut.open_vertical.eventually_mem h.vertical)
  obtain ⟨e,he,hm,hg⟩:=((eventually_mem_nhdsWithin (s:=Ioi (0:ℝ))).and ((he.and hh).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨m.motion e,hg,m.motion_smooth e h.1.peg_ok,fun p hp=>hm p hp he hp.1 (norm_pos_iff.mp (hd.trans_le hp.2.2))⟩

end Chambers.Sct.Bend.Data