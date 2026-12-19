import SkiesMiddleTrack261

/-! A regular single marked source descends in shear without
encountering a circuit or a multiple orbit. Even the weak
endpoint has a one-sided regular neighborhood. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Wheel Trine

def positive : Set Coeff := {f|Tests.Normal f ∧ 0<tr f 0}
theorem positive_convex : Convex ℝ positive := by
  intro f hf g hg a b ha hb he
  have hh := Hopf.plus_convex (show f∈Hopf.plus from ⟨hf.1.zero,hf.2⟩)
    (show g∈Hopf.plus from ⟨hg.1.zero,hg.2⟩) ha hb he
  refine ⟨⟨hh.1,?_,?_,?_,?_⟩,hh.2⟩
  · simp [hf.1.xx,hg.1.xx]
  · simpa [hf.1.xy,hg.1.xy] using he
  · simp [hf.1.yy,hg.1.yy]
  change 0<a*f 7+b*g 7
  rcases ha.eq_or_lt with rfl|ha
  · rw [zero_mul,zero_add];exact mul_pos (by linarith only [he]) hg.1.pole
  exact add_pos_of_pos_of_nonneg (mul_pos ha hf.1.pole) (mul_nonneg hb hg.1.pole.le)

theorem count_eq {f g : Coeff} (h : JoinedIn U f g) : (field f).cycles.encard=(field g).cycles.encard := by
  have he := mk_eq_of_joined h.joined_subtype
  have ht : (sphereOrbits f).encard = (sphereOrbits g).encard :=
    Capture.count_constant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      (ConnectedComponents.coe_eq_coe'.mp he) mem_connectedComponent
  rwa [sphere_count_eq (nonneutral h.source_mem),sphere_count_eq (nonneutral h.target_mem)] at ht

structure Source (w : Data) : Prop where
  h : w.Roots
  ht : 0<tr w.f w.q
  hu : 0<test w
  reg : w.f∈U
  one : sizes w.f w.q=(1,1)
namespace Source
variable {w : Data} {t : ℝ} (h : Source w)
include h
theorem origin : Start (core w) := starts h.h h.ht h.reg (congrArg Prod.snd h.one)
theorem turns : Turns w := (occupied_focus (occupied_iff.mpr (show (sizes w.f w.q).2≠0 by rw [h.one];exact one_ne_zero))).2
theorem up : 0<rate w := (mul_pos h.h.hC h.ht).trans_eq h.h.tq
theorem drive (ht : t∈Icc 0 (rate w)) : ¬circuit (atRate w t).f ∧ Node.Elliptic.Trap (core (atRate w t)) := by
  have hr := at_roots h.h t
  have hp := at_turns h.h h.turns ht
  have hd := hr.marked.2.1.2.trans_eq (track hr).2.symm
  obtain ⟨hc,hb⟩ := h.origin.forward (advance h.h (sub_nonpos.mpr ht.2)) (core_rotor hr hp) hd
  exact ⟨core_safe hr h.hu hp hc,hb⟩
theorem near (ht : t∈Icc 0 (rate w)) : ∀ᶠ g in 𝓝 (core (atRate w t)),g∈positive→g∈U := by
  obtain ⟨hc,hb⟩ := h.drive ht
  filter_upwards [adjacent (at_roots h.h t) h.hu (at_turns h.h h.turns ht) hc hb] with g hg hp
  exact hg hp.1 hp.2
theorem at_pos (ht : 0<t) : core (atRate w t)∈positive :=
  ⟨normal (at_roots h.h t),(Median.at_pos h.h ht).trans_eq (track (at_roots h.h t)).1.symm⟩
theorem joined (ht : t∈Ioc 0 (rate w)) : JoinedIn U (core (atRate w t)) (core w) := by
  have hu : JoinedIn (Icc t (rate w)) t (rate w) :=
    ((convex_Icc t (rate w) : Convex ℝ _).isPathConnected ⟨t,le_rfl,ht.2⟩).joinedIn t ⟨le_rfl,ht.2⟩ _ ⟨ht.2,le_rfl⟩
  have hh := hu.map (continuous_core h.h).continuousOn
  rw [rt_self] at hh
  apply hh.mono
  rintro _ ⟨v,hv,rfl⟩
  exact (h.near ⟨ht.1.le.trans hv.1,hv.2⟩).self_of_nhds (h.at_pos (ht.1.trans_le hv.1))

theorem similar : ∀ᶠ g in 𝓝 (core (atRate w 0)),g∈positive → JoinedIn U g (core w) := by
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp (h.near ⟨le_rfl,h.up.le⟩)
  let B := Metric.ball (core (atRate w 0)) ε
  have hB : B∈𝓝 (core (atRate w 0)) := Metric.ball_mem_nhds _ hε
  have hh := (continuous_core h.h).continuousAt.eventually hB
  have hm : ∀ᶠ t in 𝓝[>] (0:ℝ), t∈Ioc 0 (rate w) := Ioc_mem_nhdsGT h.up
  obtain ⟨t,ht,hv⟩ := (hm.and (hh.filter_mono nhdsWithin_le_nhds)).exists
  have hp : core (atRate w t)∈B∩positive := ⟨hv,h.at_pos ht.1⟩
  have hc : IsPathConnected (B∩positive) := ((convex_ball _ _).inter positive_convex).isPathConnected ⟨_,hp⟩
  filter_upwards [hB] with g hg hg'
  exact ((hc.joinedIn g ⟨hg,hg'⟩ _ hp).mono (fun _ hh=>he hh.1 hh.2)).trans (h.joined ht)

theorem thin : ∀ᶠ d in 𝓝[>] (0:ℝ),noPair (bias (core (atRate w 0)) d) := by
  let k := core (atRate w 0)
  have hz : tr k 0=0 := (track (at_roots h.h 0)).1.trans (at_weak h.h)
  have hc : (field (core w)).cycles.encard=1 :=
    (move h.h).conjugacy.cycle_count.symm.trans (congrArg Prod.fst h.one)
  filter_upwards [(bias_limit k 1).eventually h.similar,self_mem_nhdsWithin] with d hd hx
  change 0<d at hx
  rw [one_mul] at hd
  have he := (normal (at_roots h.h 0)).biased d
  have hj := hd ⟨he,by rw [bias_tr,hz];linarith only [hx]⟩
  have hg : (sizes (bias k d) 0).2≤1 :=
    (Set.encard_mono (show (field _).nest _⊆(field _).cycles from fun _ h=>h.1)).trans_eq ((count_eq hj).trans hc)
  exact (Wheel.noPair_near hj.source_mem he.zero hg).self_of_nhds he.zero
end Source
end Chambers.Skies.Median