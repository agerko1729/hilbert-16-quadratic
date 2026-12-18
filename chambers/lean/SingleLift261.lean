import SingleLower261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Flank.Arch
variable {g j x a t u b : ℝ}

theorem Lift.slight (h : Lift g j x a 0) : ∃t,0<t ∧ Lift g j x a t := by
  have he : ∀ᶠ t in 𝓝 (0:ℝ),Lift g j x a t := Lift.near (j:=fun _ :ℝ=>j) (x:=fun _ :ℝ=>x)
    (a:=fun _ :ℝ=>a) (t:=id) continuousAt_const continuousAt_const continuousAt_const continuousAt_id h le_rfl
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ),0<t := self_mem_nhdsWithin
  exact (hp.and (he.filter_mono nhdsWithin_le_nhds)).exists

theorem strip (j x a : ℝ → ℝ)
    (hc : ∀s∈unitInterval,ContinuousAt j s ∧ ContinuousAt x s ∧ ContinuousAt a s)
    (he : ∀s∈unitInterval,Lift g (j s) (x s) (a s) 0)
    (h : Lift g (j 0) (x 0) (a 0) t) (k : Lift g (j 1) (x 1) (a 1) u) (ht : 0<t) (hu : 0<u) :
    JoinedIn Twin.Pair.mixed (make g (j 0) (x 0) (a 0) t).boat (make g (j 1) (x 1) (a 1) u).boat := by
  have hh : ∀ᶠ d in 𝓝 (0:ℝ),∀s∈unitInterval,Lift g (j s) (x s) (a s) d := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    obtain ⟨hj,hx,ha⟩ := hc s hs
    exact Lift.near (z:=((0:ℝ),s)) (hj.comp_of_eq continuousAt_snd rfl)
      (hx.comp_of_eq continuousAt_snd rfl) (ha.comp_of_eq continuousAt_snd rfl) continuousAt_fst (he s hs) le_rfl
  have hp : ∀ᶠ d in 𝓝[>] (0:ℝ),0<d := self_mem_nhdsWithin
  obtain ⟨d,hd,ht,hu,he⟩ := (hp.and (((eventually_lt_nhds ht).and
    ((eventually_lt_nhds hu).and hh)).filter_mono nhdsWithin_le_nhds)).exists
  have hx := cross (g:=g) j x a (fun _ => d)
    (fun s hs => ⟨(hc _ hs).1,(hc _ hs).2.1,(hc _ hs).2.2,continuousAt_const⟩)
    (fun s hs => ⟨he _ hs,hd⟩)
  exact (h.drift hd ht.le).trans (hx.trans (k.drift hd hu.le).symm)

theorem Lift.climb (h : Lift g j x a t) (ht : 0<t) (hb : a≤b) :
    ∃s,Lift g j x b s ∧ 0<s ∧ JoinedIn Twin.Pair.mixed (make g j x a t).boat (make g j x b s).boat := by
  have ha := (angle₀ h.high).mp (h.keep le_rfl ht.le).2
  have hf (u) (hu : a≤u) := h.toFloor.lift (h.high.trans_le hu) (h.toFloor.raise h.high hu ha)
  obtain ⟨s,hs,hk⟩ := (hf b hb).slight
  have hw := strip (fun _=>j) (fun _=>x) (Binest.Simul.mix a b)
    (fun _ _ => ⟨continuousAt_const,continuousAt_const,(Binest.Simul.blending _ _).continuousAt⟩)
    (fun r hr => hf _ (by unfold Binest.Simul.mix;linarith only [mul_nonneg hr.1 (sub_nonneg.mpr hb)]))
    (by rw [Binest.Simul.start];exact h) (by rw [Binest.Simul.finish];exact hk) ht hs
  refine ⟨s,hk,hs,?_⟩
  simpa only [Binest.Simul.start,Binest.Simul.finish] using hw
end Chambers.Flank.Arch