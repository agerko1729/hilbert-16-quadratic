import CrowdTurnback261
import SecBorder261
/-! Uniform compactness for nonexpanding crossings through
the open secant. Applied at a zero of the first quantity. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.CrowdPair.Route
open Wheel
variable {L : Route} {t s x : ℝ}

theorem before (hk : t∈L.seen) (hs : 0<s) (ht : s<t) : s∈L.seen := by
  obtain ⟨x,K,h⟩ := hk
  have hi : s∈L.interval := ⟨hs,ht.trans h.ht.2⟩
  obtain ⟨G,hG,_,hm⟩ := (L.turn _ hi _ h.ht ht).orbit h.guard h.regular
    (L.rotor _ hi) (L.trace _ hi) (L.center _ hi) (Zeros.finite (leading_of_good_infinity (L.good _ hi)) (L.simple _ hi))
  obtain ⟨r,hh⟩ := L.crossing hi hG hm
  exact ⟨r,G,hh⟩

theorem bound (hs : 0<s) (hk : s∉L.seen) : closure L.seen ⊆ Iic s :=
  closure_minimal (fun _ ht => le_of_not_gt fun h => hk (before ht hs h)) isClosed_Iic

theorem weak_limit (ht : t∈L.interval) (hx : x∈Icc (0:ℝ) 1) (hs : Limit.WithCut.Expands (L.F t))
    (he : ∃ᶠ w in 𝓝 (L.F t,Lift.up (peg x)), Limit.pointed w.1 w.2) :
    ∃ K, L.Crossing t x K := by
  obtain ⟨z,T,hz,hp⟩ := Limit.WithCut.pointed_limit (L.simple _ ht) (L.good _ ht) hs (notweak ht hx)
    he
  have hm : peg x∈range (affine ∘ z) := ⟨0,by rw [comp_apply,hp,Lift.affine_up]⟩
  have hn : vel (L.F t) (peg x)≠0 := by simpa [hp,Lift.affine_up] using hz.toTrajectory.affine_moving (hz.interior 0).ne'
  have ha := hx.1.lt_of_ne (fun he=>hn (he ▸ (L.rotor _ ht).base))
  have hb := hx.2.lt_of_ne (fun he=>hn (he.symm ▸ L.saddle _ ht))
  have hu := peg_marks (L.rotor _ ht) (L.focus _ ht) (L.saddle _ ht) (L.index _ ht) ⟨ha,hb⟩ hz.projects hm
  exact ⟨_,ht,ha,hz.projects,hu,(L.guard ht hz.projects hu).orbit_rim hz.projects hm⟩


end Chambers.CrowdPair.Route

namespace Chambers.Fence.Crowd
open Wheel SecPair.Base
variable {P : SecPair.Base} {t : ℝ}

theorem Edge.block (h : Edge P) (ht : t∈h.1.path.interval) (hs : 0<tr (P.F t) (Wheel.peg 1)) :
    ∀ᶠ Q in 𝓝 P,∀ b : Lobe Q,¬Ready Q → t∉b.path.seen := by
  let pair := fun w : SecPair.Base × ℝ => (w.1.F t,Lift.up (Wheel.peg w.2))
  have hc : Continuous pair := (contF.comp (continuous_fst.prodMk continuous_const)).prodMk
    (Lift.continuous_up.comp (continuous_snd.prodMk continuous_const))
  have ha : ∀ᶠ Q in 𝓝 P, ∀ x∈Icc (0:ℝ) 1, ¬Limit.pointed (Q.F t) (Lift.up (Wheel.peg x)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x hx
    by_contra! hh
    obtain ⟨K,hk⟩ := CrowdPair.Route.weak_limit ht hx (CrowdPair.Route.expanding ht hs) ((hc.tendsto (P,x)).frequently hh)
    exact h.no_seen ⟨x,K,hk⟩
  filter_upwards [ha] with Q hq b hn
  rintro ⟨x,K,hk⟩
  exact hq x ⟨hk.positive.le,hk.below.le⟩ (hk.extend (fun e=>hn ⟨b,e⟩)).2

theorem Lobe.early (w : Lobe P) (hd : 0<P.d) (hf : P.first<0) (ht : 0<t)
    (hb : 0<tr (P.F t) (Wheel.peg 1)) (hn : t∉w.path.seen) : Ready P := by
  refine ⟨w,CrowdPair.Route.sufficient (w.starts hf) fun u hu hp => ⟨w.bounded hu,?_⟩⟩
  exact P.chord ⟨hp.le,CrowdPair.Route.bound ht hn hu⟩ (by simpa [flow] using hd) hb

theorem Edge.works (h : Edge P) : ∀ᶠ Q in 𝓝 P,Q.first<0 → Ready Q := by
  have hc : Continuous (fun z : SecPair.Base × ℝ => tr (z.1.F z.2) (Wheel.peg 1)) :=
    Zeros.tr_continuous.comp (contF.prodMk continuous_const)
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<tr (P.F t) (Wheel.peg 1) := by
    have hz : 0<tr (P.F 0) (Wheel.peg 1) := by simpa [flow] using h.2.1
    exact ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
      ((hc.tendsto (P,0)).eventually (eventually_gt_nhds hz))).filter_mono nhdsWithin_le_nhds
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ),t∈h.1.path.interval := Ioo_mem_nhdsGT P.length
  obtain ⟨t,ht,hh⟩ := (he.and hh).exists
  have hU : ∀ᶠ Q in 𝓝 P, 0<tr (Q.F t) (Wheel.peg 1) :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually ((hc.tendsto (P,t)).eventually (eventually_gt_nhds hh))
  filter_upwards [h.block ht hh,hU,h.1.near,
    cont_trace.continuousAt.eventually_const_lt h.2.1] with Q h₁ h₂ w hd hf
  by_contra hn
  exact hn (w.early hd hf ht.1 h₂ (h₁ w hn))


end Chambers.Fence.Crowd
