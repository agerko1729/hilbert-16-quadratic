import SkiesMiddleFirst261
import SkiesMiddleObstacle261

/-! Exclusion of the finite wall in the one-orbit regimes. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Chart Wheel Trine
def Lit (w : Data) (s : ℝ) : Prop :=
  (tr w.f w.q=0 ∧ s*ell w<0) ∨ (0<s*tr w.f w.q ∧ ∃G,Binest.Circle w.f w.q G)
def Turns (w : Data) := tr w.f w.q^2<4*det w.f w.q

variable {w : Data} {s:ℝ} (h : w.Roots)
include h
theorem Lit.turns (hl : Lit w s) : Turns w := by
  unfold Turns
  rcases hl with ⟨ht,_⟩|⟨_,G,hG⟩
  · rw [ht];linarith only [h.marked.2.1.2]
  simpa only [Node.Focus,trace_jac,determinant_jac] using hG.focus
theorem core_rotor (ht : Turns w) : Rotor (core w) := by
  have hf : Node.Focus (jac w.f w.q) := by rw [Node.Focus,trace_jac,determinant_jac];exact ht
  exact rotor_push h.zn.2.1 hf (move h) (by rw [act_id,add_neg_cancel])
    (by change 0<determinant Id2*Network.sense w.f w.q;rw [h.sense];simpa [Id2,determinant,wedge] using center_level h)

theorem wraps (ht : Turns w) (G : Set Plane) (hG : (field w.f).PeriodicOrbit G) :
    FourCycles.Surrounds G w.q := by
  obtain ⟨q,⟨hz,hd⟩,hh,_⟩ := FourCycles.periodic_orbit_mark hG
  rw [field_trace,field_det] at hd
  have hp := (exclusive h ht).1
  rcases h.marks ((field_eval _ _).symm.trans hz) (by linarith only [hd,sq_nonneg (tr w.f q)]) with rfl|rfl|rfl
  · exact (hp.not_gt (h.west_need hG hh).1).elim
  · exact hh
  exact (hp.not_gt (h.east_need hG hh).1).elim

theorem core_safe (hu : 0<test w) (ht : Turns w) (hs : Safe (core w) 0) : ¬circuit w.f := by
  intro hh
  obtain ⟨N⟩ := network_of_circuit hh
  have hN := pivot h ht N
  have hint := (is_finite h hN hu).1
  obtain ⟨t,hq,hw,he⟩ := Gain.meets hN (Gain.sided h.chart.1 (three h).angle (three h).k)
  obtain ⟨K,hK,hq',hsep⟩ := Wheel.confined_carrier hint hq
  have hw' : (affine t-w.q).2=0 := by
    change t.1.2/t.2-w.q.2=0
    rw [show t.1.2=t.2*w.q.2 from he,mul_div_cancel_left₀ _ hw.ne',sub_self]
  have ha : Anchored w.f w.q K := by
    refine ⟨hK,_,hq',?_⟩
    simp [ang,hom,hw',h.chart.1.2.2.1]
  apply Safe.pull (move h) _ K ha hsep
  rwa [act_id,add_neg_cancel]

theorem lit_birth (hl : Lit w s) (ht : 0<s*tr (core w) 0→Tests.Signed (field (core w)) 0 s) :
    ((field (core w)).hyperbolicNest 0).Nonempty ∨
    (tr (core w) 0=0 ∧ s*Hopf.first (core w) 0<0) := by
  rcases hl with ⟨he,hf⟩|⟨he,G,hG⟩
  · obtain ⟨u,hu,hh⟩ := first_mul h he
    right
    refine ⟨(track h).1.trans he,?_⟩
    rw [first_core h,hh,mul_left_comm]
    exact mul_neg_of_pos_of_neg hu hf
  left
  have hg := hG.push (move h)
  rw [act_id,add_neg_cancel] at hg
  have hk := ht (by rwa [(track h).1])
  exact ⟨_,hk.member ((field_eval _ _).trans hg.zero) hg.orbit hg.around⟩

theorem lit_safe (hu : 0<test w) (hl : Lit w s) (he : s= -1 ∨ (s=1 ∧ tr w.f w.s<0)) : ¬circuit w.f := by
  have hw := hl.turns h
  have hd := h.marked.2.1.2.trans_eq (track h).2.symm
  have hs := simple_push (move h) h.regular_roots
  have hi := leading_of_good_infinity (mt (move h).inverse.infinity h.chart.infty.1)
  have ht : 0≤s*tr (core w) 0 := by
    rw [(track h).1];rcases hl with hh|hh
    · rw [hh.1,mul_zero]
    exact hh.1.le
  have he' (g : Coeff) (hg : Radius g (tr w.f w.s<0)) (hn : 0<s*tr g 0) : Tests.Signed (field g) 0 s := by
    rcases he with rfl|⟨rfl,hq⟩
    · exact hg.sink (by linarith only [hn])
    exact hg.source hq (by linarith only [hn])
  have hh := core_near h hu
  have hp := lit_birth h hl (he' _ (hh.self_of_nhds (normal h)))
  have hh' : ∀ᶠ d in 𝓝[>] (0:ℝ),noPair (bias (core w) (s*d)) := by
    filter_upwards [(bias_limit (core w) s).eventually hh,self_mem_nhdsWithin] with d hd hx
    have hn := (normal h).biased (s*d)
    have hq : 0<s*tr (bias (core w) (s*d)) 0 := by
      change 0<d at hx
      rw [bias_tr];rcases he with rfl|⟨rfl,_⟩ <;> linarith only [hx,ht]
    exact unique_of_signed hn.zero (he' _ (hd hn) hq)
  apply core_safe h hu hw
  intro K hK ha
  have hb := hK.guard (core_rotor h hw) hd
  rcases he with rfl|⟨rfl,_⟩
  · simp only [neg_one_mul,neg_lt_zero,neg_nonneg] at ht hp hh'
    exact hb.obstruction ha hi hs hd ht hh' hp
  simp only [one_mul] at ht hp hh'
  exact hb.source_obstruction ha hi hs hd ht hh' hp
end Chambers.Skies.Median