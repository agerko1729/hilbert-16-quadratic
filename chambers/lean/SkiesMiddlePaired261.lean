import SkiesMiddleBarriers261

/-! Earlier paired nests rule out later finite circuits:
a hypothetical outer circuit forces a third orbit in a
small inward detuning of the earlier field. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Wheel Trine
variable {f g k m : Coeff} {w : Data} {K H G : Set Plane} {s t : ℝ}
namespace Body
variable (h : Body f)
include h
theorem precisely {I J : Set Plane} (he : ¬neutral f) (hc : Tests.Ceiling (field f) 0)
    (hI : (field f).PeriodicOrbit I) (hJ : (field f).PeriodicOrbit J) (hn : I≠J) :
    (field f).nest 0={I,J} := by
  have hm (G) (hg : (field f).PeriodicOrbit G) : G∈(field f).nest 0 :=
    ⟨Return.orbit_isolated he hg,(field_eval _ _).trans h.rotor.base,h.enc _ hg⟩
  have hs : {I,J}⊆(field f).nest 0 := pair_subset (hm _ hI) (hm _ hJ)
  symm;apply (toFinite ({I,J}:Set (Set Plane))).eq_of_subset_of_encard_le hs
  rw [encard_pair hn];exact hc

theorem no_exterior (b : Bands f g k K H) 
    (hG : (field f).PeriodicOrbit G) (hE : G⊆(inner K)ᶜ) : False := by
  obtain ⟨I,J,hI,hi,hi',hJ,hj,hj',hn⟩ := b.forces h.rotor h.positive h.trace h.finite
  have he := h.no_neutral ⟨I,J,hI,hi,hJ,hj,hn⟩
  have hm := h.precisely he h.bound hI hJ hn
  have hs : G∈(field f).nest 0 :=
    ⟨Return.orbit_isolated he hG,(field_eval _ _).trans h.rotor.base,h.enc G hG⟩
  rw [hm] at hs
  rcases hs with rfl|hs
  · exact b.outside h.rotor h.positive hI hi hi' hE
  have hs : G=J := hs
  subst G
  obtain ⟨z,_,_,_,rfl⟩ := hJ
  exact hE (mem_range_self 0) (hj' (mem_range_self 0))

end Body

theorem wall_after (ho : Retreat f m) (hl : Localized f) (ha : Covered f)
    (n : Guard m G) (hs : Separate m G) : False := by
  have h := hl.self
  obtain ⟨g,k,K,H,hb⟩ := ha
  obtain ⟨p,hp,he⟩ := n.knot hs
  have hz := ho.zero p he
  have hn := n.nonzero hp.1
  obtain ⟨r,hr,hq⟩ := hb.big.point hn
  have hr' : r<1 := by
    by_contra! ht
    apply hn
    apply hb.push.sole _ hz
    rcases ht.eq_or_lt with ht|ht
    · rw [←ht,one_smul] at hq
      exact Guard.rim_closure hq
    have hh := rim_inner hq ⟨(inv_pos.mpr hr).le,inv_lt_one_of_one_lt₀ ht⟩
    rw [inv_smul_smul₀ hr.ne'] at hh
    exact subset_closure hh
  have hv : Tendsto (fun d=>bias f (-d)) (𝓝[>] (0:ℝ)) (𝓝 f) := by
    simpa only [neg_one_mul] using bias_limit f (-1)
  obtain ⟨d,hd,h₁,h₂⟩ := (eventually_mem_nhdsWithin.and (hl.neg.and (hv.eventually (hb.near h.rotor)))).exists
  have h₂ := h₂ h₁.rotor.base
  have hh : 0<spin (bias f (-d)) (r • p) := by
    rw [bias_spin];exact h.rotor.inner hn (by simp [spin,hz,wedge]) ⟨hr,hr'⟩
  obtain ⟨J,hJ,hout,_⟩ := ho.shell hd n h₁.rotor h₂.big h₂.out.exits h₁.finite
    (rim_inner hp ⟨hr.le,hr'⟩) (fun e=>inner_ne e hq.1) hh
  exact h₁.no_exterior h₂ hJ hout

theorem retreat (h : w.Roots) (ht : 0≤t) : Retreat (core w) (core (w.skew t)) := by
  refine ⟨fun x=>?_,fun x he=>?_⟩
  · rw [core_vel h,core_vel (h.turn t),show (w.skew t).q=w.q from rfl,h.tilt,wedge_flip,vel,vel,Chart.Tilt.sign]
    exact neg_nonpos.mpr (mul_nonneg ht (sq_nonneg _))
  rw [core_vel (h.turn t),show (w.skew t).q=w.q from rfl,h.tilt] at he
  rw [core_vel h]
  exact (Chart.Tilt.fixed _ _).subset he

structure Double (w : Data) : Prop where
  h : w.Roots
  ht : 0<tr w.f w.q
  hu : 0<test w
  focus : Turns w
  pair : Spoke.Pair (core w) 0
namespace Double
variable (h : Double w)
include h
theorem loc : Localized (core w) := localized h.h h.hu h.focus h.ht
theorem cover : Covered (core w) := h.loc.covered h.pair
theorem later (hf : Turns (atRate w t)) (ht : rate w≤t) : ¬circuit (atRate w t).f := by
  have hr := at_roots h.h t
  apply core_safe hr h.hu hf
  intro K hK he
  exact wall_after (retreat h.h (sub_nonneg.mpr ht)) h.loc h.cover
    (hK.guard (core_rotor hr hf) (hr.marked.2.1.2.trans_eq (track hr).2.symm)) he

theorem safe : ¬circuit w.f := by
  have hf : Turns (atRate w (rate w)) := by rw [rt_self];exact h.focus
  simpa only [rt_self] using h.later hf le_rfl
theorem regular : w.f∈U := by
  have hi := h.loc.self.no_neutral h.pair
  have ht := mt (move h.h).orbital.carry_neutral hi
  have hg := affine_good h.h h.focus h.ht.ne'
  exact (regular_iff _).mpr (fun he=>he.elim hg (fun he=>he.elim h.h.chart.infty.1 (fun he=>he.elim ht h.safe)))
theorem counted : sizes w.f w.q=(2,2) := by
  rw [(move h.h).sizes_eq,act_id,add_neg_cancel]
  exact h.loc.self.counted h.pair
end Double
end Chambers.Skies.Median