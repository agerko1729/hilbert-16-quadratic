import WeakSingle261

/-! Local cycle capture inside a compact region that
contains no stationary point besides a focal mark.
Saddle circuits elsewhere remain allowed. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Limit
variable {f : Coeff} {B : Set Space}

theorem focus_period_bound (hfin : (fixed f).Finite) (hc : IsClosed B)
    (hB : ∀ p∈B, p∈fixed f → Angle.focus f p) :
    ∃ D : ℝ, ∀ᶠ g in 𝓝 f, ∀ z T, ClosedOrbit g z T → range z ⊆ B → T<D := by
  have h : ∀ᶠ a : Coeff × ℝ in (𝓝 f ×ˢ atTop), ¬∃ z, ClosedOrbit a.1 z a.2 ∧ range z ⊆ B := by
    apply Filter.mem_iff_ultrafilter.mpr
    intro l hl
    apply Ultrafilter.eventually_not.mpr
    intro hh
    obtain ⟨z,hz⟩ := hh.choice
    have hf := tendsto_fst.mono_left hl
    have ht := tendsto_snd.mono_left hl
    have hor := hz.mono (fun _ h => h.1)
    obtain ⟨x,_,hx⟩ := Solution.extract (hor.mono fun _ h => h.toTrajectory.solution) hf
    have hv : limitOrbit l Prod.fst Prod.snd x := ⟨z,hor,hx⟩
    obtain ⟨p,hp,he⟩ := (hv.ends hf ht hfin).2
    apply long_nonfocal hf ht hv he
    apply hB _ _ hp
    exact hc.mem_of_tendsto he (Eventually.of_forall (fun t =>
      hc.mem_of_tendsto (hx t) (hz.mono (fun _ h => h.2 (mem_range_self t)))))
  obtain ⟨P,hP,Q,hQ,h⟩ := eventually_prod_iff.mp h
  obtain ⟨D,hD⟩ := eventually_atTop.mp hQ
  refine ⟨D,hP.mono (fun g hg z T hz hs => ?_)⟩
  exact lt_of_not_ge fun he => h hg (hD T he) ⟨z,hz,hs⟩

theorem focus_capture (hfin : (fixed f).Finite) (hc : IsClosed B)
    (hB : ∀ p ∈ B, p∈fixed f → Angle.focus f p)
    {S : Set Space} (hS : ∀ p ∈ B, p∈fixed f → S∈𝓝 p)
    (hG : ∀ z T, ClosedOrbit f z T → ∀ t, S ∈ 𝓝 (z t)) :
    ∀ᶠ g in 𝓝 f, ∀ z T, ClosedOrbit g z T → range z ⊆ B → range z ⊆ S := by
  obtain ⟨D,hD⟩ := focus_period_bound hfin hc hB
  apply Filter.mem_iff_ultrafilter.mpr
  intro l hl
  by_contra hn
  change ¬∀ᶠ g in (l:Filter Coeff), ∀ z T, ClosedOrbit g z T → range z ⊆ B → range z ⊆ S at hn
  have he := Ultrafilter.eventually_not.mpr hn
  push Not at he
  obtain ⟨z,hz⟩ := he.choice
  obtain ⟨T,hT⟩ := hz.choice
  have hf := tendsto_id.mono_left hl
  have hz := hT.mono fun _ h => h.1
  have hb : ∀ᶠ g in (l:Filter Coeff), T g ∈ Icc 0 D := by
    filter_upwards [hT,hD.filter_mono hl] with g h h' using ⟨h.1.pos.le,(h' _ _ h.1 h.2.1).le⟩
  obtain ⟨x,hx,hx'⟩ := Solution.extract (hz.mono fun _ h => h.toTrajectory.solution) hf
  have hs (t) : S∈𝓝 (x t) := by
    by_cases he : compact f (x 0)=0
    · rw [congrFun (hx.const_of_zero he) t]
      exact hS _ (hc.mem_of_tendsto (hx' 0) (hT.mono fun _ hh => hh.2.1 (mem_range_self 0))) ⟨hx.mem _,he⟩
    obtain ⟨P,hP⟩ := closed_of_limit hf hz hb (hx.trajectory he) hx'
    exact hG _ _ hP t
  obtain ⟨_,h,h'⟩ := (hT.and (inside hf hz (hb.mono fun _ h => h.2) hx' hs)).exists
  exact h.2.2 h'

end Chambers.Limit

namespace Chambers.Node.Elliptic
open Chambers.Affine Wheel
variable {f : Coeff} {K B : Set Plane}

def Protected (f : Coeff) := ∃ B : Set Plane, IsCompact B ∧
  (∀ p∈B, vel f p=0 → p=0) ∧
  (∀ᶠ g in 𝓝 f, g ∈ Hopf.plus → ∃ G, (field g).PeriodicOrbit G ∧ G ⊆ B)

theorem Weak.protected_no_circuit (h : Weak f) (ht : Testable f) (hp : Protected f) : ¬circuit f := by
  intro hc
  obtain ⟨K,hK,hsep⟩ := h.sole.network h.rotor h.inf (by rw [h.nodal];norm_num) hc
  obtain ⟨B,hB,hz,hg⟩ := hp
  have ha {p} (hp : p∈Lift.up '' B) (he : p∈Limit.fixed f) : 0<p.2 ∧ affine p=0 := by
    obtain ⟨q,hq,rfl⟩ := hp
    have hh := Wheel.up_pos q
    have h₁ := (finite_zero hh.ne' he.2).2
    rw [Lift.affine_up] at h₁ ⊢
    exact ⟨hh,hz _ hq h₁⟩
  have h₁ : ∀ p∈Lift.up '' B, p∈Limit.fixed f → Angle.focus f p := by
    intro p hp he
    obtain ⟨hw,hq⟩ := ha hp he
    exact ⟨he,hw,by rw [hq,h.trace];linarith only [h.sole.2.1]⟩
  let S := affine ⁻¹' inner K
  have ho := inner_open hK.finiteSize.isClosed
  have h₂ : ∀ p∈Lift.up '' B, p∈Limit.fixed f → S∈𝓝 p := by
    intro p hp he
    obtain ⟨hw,hq⟩ := ha hp he
    exact (Ridge.affine_cont hw).preimage_mem_nhds (ho.mem_nhds (hq.symm ▸ hK.origin))
  have h₃ : ∀ z T, ClosedOrbit f z T → ∀ t, S∈𝓝 (z t) := by
    intro z T hz t
    have he := hK.enclosed hsep h.sole.2.1 hz.projects (h.sole.surrounds _ hz.projects)
    exact (Ridge.affine_cont (hz.interior t)).preimage_mem_nhds (ho.mem_nhds (he (mem_range_self t)))
  have hb := Limit.focus_capture (Limit.simple_finite_fixed h.sole.simple h.inf)
    (hB.image Lift.continuous_up).isClosed h₁ h₂ h₃
  apply ht.eliminate hK h.sole h.trace.ge h.inf h.nodal h.unique
  apply Eventually.frequently
  filter_upwards [(bias_limit f 2).eventually (hg.and hb),self_mem_nhdsWithin] with d hh hd
  have ht : 0<tr (bias f (2*d)) 0 := by rw [bias_tr,h.trace];linarith only [show 0<d from hd]
  obtain ⟨G,hG,hs⟩ := hh.1 ⟨(h.rotor.biased _).base,ht⟩
  obtain ⟨z,T,hz,he⟩ := Lift.of_periodic hG
  have hv := hh.2 z T hz (he.subset.trans (image_mono hs))
  refine ⟨G,hG,?_⟩
  rw [←lift_eq he]
  rintro _ ⟨s,rfl⟩;exact hv (mem_range_self s)

end Chambers.Node.Elliptic
