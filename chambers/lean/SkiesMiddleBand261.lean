import SkiesMiddlePaired261

/-! Two finite-sector double nests over the same equilibra
are connected along the shear interval. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Wheel Trine
variable {f g : Coeff} {w : Data} {s t : ℝ}
@[simp] theorem reset (w : Data) (s t : ℝ) : atRate (atRate w s) t=atRate w t := by
  rw [atRate,rt]
  unfold atRate Data.skew
  congr 1
  ring
theorem pair_move (h : w.Roots) (hp : Spoke.Pair w.f w.q) : Spoke.Pair (core w) 0 := by
  obtain ⟨I,J,hI,hS,hJ,hT,hn⟩ := hp
  let b := (move h).conjugacy
  have hm : b.map w.q=0 := by change act Id2 _+_=0;rw [act_id,add_neg_cancel]
  rw [←hm]
  exact ⟨_,_,b.periodic hI,FourCycles.Conjugacy.surrounds_map b.map hS,b.periodic hJ,
    FourCycles.Conjugacy.surrounds_map b.map hT,b.map.injective.image_injective.ne hn⟩
theorem Double.of_pair (h : w.Roots) (ht : 0<tr w.f w.q) (hu : 0<test w) (hp : Spoke.Pair w.f w.q) : Double w := by
  refine ⟨h,ht,hu,?_,pair_move h hp⟩
  obtain ⟨I,_,hI,hS,_⟩ := hp
  exact Lit.turns h (s:=1) (.inr ⟨by simpa using ht,I,hI,hS,h.zn.2.1⟩)
theorem Double.of_count (h : w.Roots) (ht : 0<tr w.f w.q) (hu : 0<test w) (hp : 1<(sizes w.f w.q).2) : Double w := by
  obtain ⟨I,J,hI,hJ,hn⟩ := one_lt_encard_iff.mp hp
  exact .of_pair h ht hu ⟨I,J,hI.1.1,hI.2.2,hJ.1.1,hJ.2.2,hn⟩

namespace Double
variable (h : Double w)
include h
theorem up : 0<rate w := (mul_pos h.h.hC h.ht).trans_eq h.h.tq
theorem trap : Node.Elliptic.Trap (core w) := by
  have hh := h.loc.self
  exact Sct.trapped (Sct.regular_forced ((move h.h).regular.mpr h.regular) hh.rotor.base
    (by rw [hh.counted h.pair];norm_num)) hh.rotor hh.positive
theorem push (ht : t∈Icc 0 (rate w)) : Node.Elliptic.Trap (core (atRate w t)) := by
  have hh := h.loc.self
  exact h.trap.motion hh.rotor (leading_of_good_infinity hh.inf) hh.simple hh.positive hh.trace.le
    (core_rotor (at_roots h.h t) (at_turns h.h h.focus ht)) (advance h.h (sub_nonpos.mpr ht.2))
theorem wake (ht : t∈Ioc 0 (rate w)) : Wake (atRate w t) := by
  have hr := at_roots h.h t
  have hp := body hr h.hu (at_turns h.h h.focus ⟨ht.1.le,ht.2⟩) (at_pos h.h ht.1)
  have hg := ((h.push ⟨ht.1.le,ht.2⟩).birth hp.rotor (leading_of_good_infinity hp.inf) hp.simple hp.positive).self_of_nhds
  have hh := hg ⟨hp.rotor.base,hp.trace⟩
  have hh' : Tests.Forced (core (atRate w t)) (act Id2 (atRate w t).q+ -(atRate w t).q) := by
    rw [act_id,add_neg_cancel];exact hh
  obtain ⟨G,hG,hS⟩ := (pull_forced (move hr) hh').self_of_nhds hr.zn.2.1
  exact ⟨G,hG,hS,hr.zn.2.1⟩
theorem joined (hk : Double (atRate w s)) (ht : t∈Icc s (rate w)) : JoinedIn U (atRate w t).f w.f := by
  have hu : JoinedIn (Icc t (rate w)) t (rate w) :=
    ((convex_Icc t (rate w) : Convex ℝ _).isPathConnected ⟨t,le_rfl,ht.2⟩).joinedIn t ⟨le_rfl,ht.2⟩ _ ⟨ht.2,le_rfl⟩
  have hh := hu.map (continuous_rate h.h).continuousOn
  rw [rt_self] at hh
  apply hh.mono
  rintro _ ⟨v,hv,rfl⟩
  have hr := at_roots h.h v
  have hs : 0<s := hk.up.trans_eq (rt _ _)
  have hp : 0<v := hs.trans_le (ht.1.trans hv.1)
  have hf := at_turns h.h h.focus ⟨hp.le,hv.2⟩
  have hl : ¬circuit (atRate w v).f := by
    simpa only [reset] using hk.later (t:=v) (by rwa [reset]) (by rw [rt];exact ht.1.trans hv.1)
  apply (move hr).regular.mp
  exact (adjacent hr h.hu hf hl (h.push ⟨hp.le,hv.2⟩)).self_of_nhds (normal hr)
    ((at_pos h.h hp).trans_eq (track hr).1.symm)
theorem fiber (hk : Double (atRate w t)) : JoinedIn U (atRate w t).f w.f := by
  rcases le_total t (rate w) with ht|ht
  · exact h.joined hk ⟨le_rfl,ht⟩
  have hh : Double (atRate (atRate w t) (rate w)) := by rw [reset,rt_self];exact h
  simpa only [reset,rt_self] using (hk.joined hh ⟨le_rfl,by rwa [rt]⟩).symm
end Double
end Chambers.Skies.Median