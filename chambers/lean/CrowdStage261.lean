import CrowdPassport261

/-! Avoid exceptional shear at the finitely many turn times
where the algebraic test vanishes. Negative depth is harmless
because this part of the turn is beyond the intended endpoint. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Node.Elliptic (Often Free M F reachTime code detM_pos)
variable {f : Coeff} {a b t : ℝ} {s : Plane}
def permits (a b t : ℝ) (f : Coeff) := Free (F a b f t) ∨ stranded a (F a b f t)
namespace Expedition
variable (h : Expedition a b f s)
include h
theorem persists (hg : permits a b t f) : ∀ᶠ g in 𝓝 f,permits a b t g := by
  rcases hg with hg|hg
  · exact (Node.Elliptic.clears.near hg).mono fun _ h=>.inl h
  have hc : Continuous (fun g=>F a b g t) := SaddleForm.left_cont continuous_id continuous_const
  exact ((hc.tendsto f).eventually ((h.toVenture.base t).stranded hg)).mono fun _ h=>.inr h

theorem often (ht : 0<t) : Often (F a b f t) (fun g=>Free g ∨ stranded a g) := by
  let k := h.toVenture
  have hm := (k.fixed t 0).mpr h.rotor.base
  have left (hh : Often (F a b f t) Free) : Often (F a b f t) (fun g=>Free g ∨ stranded a g) :=
    hh.mono fun _ hx=>⟨hx.1,hx.2.1,.inl hx.2.2⟩
  rcases lt_trichotomy t (reachTime a b f) with hh|hh|hh
  · have hv := k.shoots ⟨ht.le,hh.le⟩
    rcases lt_trichotomy (depthAt a b f s t) 0 with hu|hu|hu
    · exact fun he=>he.self_of_nhds ⟨hm,fun _=>rfl,.inr ⟨s,hv.station,hv.saddle,hu⟩⟩
    · exact fun he=>he.self_of_nhds ⟨hm,fun _=>rfl,.inl (.inr (hv.align hu (k.lower hh).ne'))⟩
    have ha := (k.other_clear ⟨ht,hh.le⟩ hu).finite (k.simple t) (k.lower hh).ne'
    have hb := k.circuit_free ⟨ht,hh.le⟩ hu
    exact (Unfold.centered ha hv.inf hb hm (k.lower hh).ne').mono fun _ hx => ⟨hx.2.1,hx.2.2,.inl (.inr hx.1)⟩
  · exact left (Node.Elliptic.weak_often hm (by rw [hh,k.at_end]))
  exact left (Node.Elliptic.negative_often hm (by rw [k.value];exact mul_neg_of_pos_of_neg (sub_pos.mpr hh) k.falls))

theorem clearable (ht : 0<t) :
    ∃ᶠ g in 𝓝 f, (∃v,Expedition a b g v) ∧ Unfold.same g f ∧ permits a b t g := by
  have he : Often f (permits a b t) := Often.back (h.often ht) (detM_pos h.pos t).ne'
  exact (he.and_eventually h.near).mono fun g ⟨⟨hv,hs,hc⟩,hb⟩ => ⟨hb hv (Node.Elliptic.same_factor hs h.factor),hs,hc⟩

theorem avoid {S : Set ℝ} (hS : S.Finite) :
    ∃ g v, Expedition a b g v ∧ Unfold.same g f ∧ JoinedIn U f g ∧ ∀ t ∈ S,0<t → permits a b t g := by
  induction S,hS using Set.Finite.induction_on with
  | empty => exact ⟨f,s,h,fun _ => rfl,JoinedIn.refl h.regular,by simp⟩
  | @insert t T _ hT ih =>
    obtain ⟨g,v,hg,hs,hj,hv⟩ := ih
    by_cases ht : 0<t
    swap
    · refine ⟨g,v,hg,hs,hj,?_⟩
      intro s hS hs
      exact hv s (hS.resolve_left (fun he => ht (he ▸ hs))) hs
    have he : ∀ᶠ G in 𝓝 g, ∀ s ∈ T, 0<s → permits a b s G := by
      apply hT.eventually_all.mpr
      intro s hS
      by_cases hh : 0<s
      · exact (hg.persists (hv s hS hh)).mono fun _ h _ => h
      exact Eventually.of_forall fun _ h => (hh h).elim
    obtain ⟨G,⟨⟨u,hG⟩,hL,hk⟩,hj',hh⟩ := ((hg.clearable ht).and_eventually
      ((Duet.Hyper.near_join hg.regular).and he)).exists
    refine ⟨G,u,hG,fun p => (hL p).trans (hs p),hj.trans hj',?_⟩
    rintro s (rfl|hs) ht
    · exact hk
    exact hh s hs ht
end Expedition
end Chambers.Fence.Crowd
