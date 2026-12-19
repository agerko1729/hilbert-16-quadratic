import SkiesMiddleStart261

/-! A forced source period is enough for regularity away
from circuits in the finite chart. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Chart Wheel Trine
open Offset (Raw)
variable {f g : Coeff} {p q r : Plane} {M : Matrix2} {u : Plane} {w : Data}
theorem pull_forced (ha : Pushes M u f g)
    (h : Tests.Forced g (act M p+u)) : Tests.Forced f p := by
  have hh (k : Coeff) := change_spec M u k ha.nonsingular
  have he := (hh f).unique ha
  have ht : Continuous (change M u) := change_cont continuous_const continuous_const continuous_id (fun _=>ha.nonsingular)
  rw [←he] at h
  filter_upwards [(ht.tendsto f).eventually h] with k hk hz
  have hq : vel (change M u k) (act M p+u)=0 := by rw [(hh k).forward,hz,act_zero]
  obtain ⟨G,hG,hr⟩ := hk hq
  have h' := (show Binest.Circle _ _ _ from ⟨hG,hr,hq⟩).push (hh k).inverse
  simp only [act_add,inv_act _ _ ha.nonsingular,add_assoc,add_neg_cancel,add_zero] at h'
  exact ⟨_,h'.orbit,h'.around⟩

theorem forced_regular (h : w.Roots) (hu : 0<test w) (ht : 0<tr w.f w.q) (hh : ¬circuit w.f)
    (hf : Tests.Forced w.f w.q) : w.f∈U := by
  obtain ⟨G,hG,hs⟩ := hf.self_of_nhds h.zn.2.1
  have hm : Binest.Circle w.f w.q G := ⟨hG,hs,h.zn.2.1⟩
  have hv : Turns w := by simpa only [Turns,Node.Focus,trace_jac,determinant_jac] using hm.focus
  have ha := affine_good h hv ht.ne'
  have hi := h.chart.infty.1
  have he := stable h hu.le ht
  unfold Sct.Stable at he
  rw [Perturb.coefficients_field] at he
  have hr := wraps h hv
  have hb := (he (hf.robust ha hi hh hr)).no_neutral hr
  exact (regular_iff _).mpr (by rintro (h|h|h|h) <;> contradiction)

def Frame (f : Coeff) (q : Plane) := ∃ (w : Data) (M : Matrix2) (u : Plane),
  w.Roots ∧ 0<test w ∧ Pushes M u w.f f ∧ act M w.q+u=q
theorem Frame.strong (h : Frame f q) (ht : 0<tr f q) (hh : ¬circuit f)
    (hf : Tests.Forced f q) : f∈U := by
  obtain ⟨w,M,u,hw,hu,ha,rfl⟩ := h
  apply ha.regular.mpr
  exact forced_regular hw hu (ht.trans_eq (ha.eigenvalues _).1) (mt ha.orbital.carry_circuit hh) (pull_forced ha hf)
theorem normal_frame (h : PosB (Tests.unpack f).make p (Tests.shift f) r)
    (hd : distB (Tests.unpack f).make p (Tests.shift f) r≠0) :
    ∀ᶠ g in 𝓝 f, Tests.Normal g → Frame g 0 := by
  have hu : Continuous Tests.shift := by unfold Tests.shift;fun_prop
  have hc : Continuous (fun g => (Tests.unpack g).make) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [Tests.unpack,Raw.make] <;> fun_prop
  filter_upwards [h.near hd (hu.tendsto f) (hc.tendsto f)] with g hg he
  have hp := he.push.forward 0
  rw [he.zero,act_zero,zero_add] at hp
  obtain ⟨a,b,hh,hk⟩ := hg hp
  have hr : Rect (Tests.unpack g).make := by simp [Rect,Raw.make]
  obtain ⟨w,hw,ht,hm,hq,_⟩ := hh.cast hr
  refine ⟨w,_,_,hw,ht,hm.comp he.push.inverse,?_⟩
  rw [act_comp,←add_assoc,←act_add,hq,add_neg_cancel]

theorem core_frame (h : w.Roots) (hu : 0<test w) :
    ∀ᶠ g in 𝓝 (core w), Tests.Normal g → Frame g 0 := by
  have he : (Tests.unpack (core w)).make=w.f := by
    rw [core,Tests.pack (by rw [h.orig_id];exact h.zn.2.1),h.orig_id]
  have hf : Tests.shift (core w)=w.q := rfl
  have hh := @normal_frame (core w) w.p w.r
  rw [he,hf,start_dist h] at hh
  exact hh ⟨three h,by rwa [start_sign h]⟩ (h.hC.trans h.hB).ne'


theorem adjacent (h : w.Roots) (hu : 0<test w) (ht : Turns w)
    (hh : ¬circuit w.f) (hs : Node.Elliptic.Trap (core w)) :
    ∀ᶠ g in 𝓝 (core w), Tests.Normal g → 0<tr g 0 → g∈U := by
  have hv := core_rotor h ht
  have hd := h.marked.2.1.2.trans_eq (track h).2.symm
  have hi := mt (move h).inverse.infinity h.chart.infty.1
  have hc := mt (move h).inverse.orbital.carry_circuit hh
  have he := simple_push (move h) h.regular_roots
  have hb := hs.birth hv (leading_of_good_infinity hi) he hd
  filter_upwards [hb,Limit.simple_no_circuit he hi hc,core_frame h hu] with g hg hh he hz ht
  exact (he hz).strong ht hh (hg ⟨hz.zero,ht⟩)
end Chambers.Skies.Median