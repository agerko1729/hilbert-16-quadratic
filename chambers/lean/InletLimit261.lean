import SecRecover261
import SpokeEnd261
import SctJumpHeld261

/-! A period bound for nonexpanding returns that stay in a fixed
closed region. Expansion of saddles outside the region is unnecessary. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Limit.Inlet
open Chambers.Return
variable {ι : Type*} {l : Ultrafilter ι} {f : Coeff} {F : ι → Coeff}
  {T : ι → ℝ} {z : ι → ℝ → Space} {x : ℝ → Space}


variable {S : Set Space} {p : Space}
abbrev Expands:=AffineLocal.Expands

theorem localized (h : SimpleZeros f) (hi : ¬badInfinity f):LocalUpper f S:=
  ⟨simple_finite_fixed h hi,fun _ hp _ hh=>simple_coordinates h hi hp hh⟩

def pointed (S : Set Space) (f : Coeff) (p : Space) :=
  ∃ z T, ClosedOrbit f z T ∧ growth f z T≤1 ∧ z 0=p ∧ range z ⊆ S

theorem pointed_limit (h₁ : SimpleZeros f) (h₂ : ¬badInfinity f) (h₃ : Expands f S) (hc : IsClosed S)
    (hw : ¬weak f p) (he : ∃ᶠ w : Coeff × Space in 𝓝 (f,p), pointed S w.1 w.2) :
    ∃ z T, ClosedOrbit f z T ∧ z 0=p := by
  obtain ⟨D,hD⟩ := AffineLocal.expanding_bound (localized h₁ h₂) (localized (Wheel.simple_rev h₁) (Node.neg_infinity h₂)) h₂ h₃ hc
  by_contra hn
  apply he
  apply Filter.mem_iff_ultrafilter.mpr
  intro l hl
  apply Ultrafilter.eventually_not.mpr
  intro hh
  obtain ⟨z,hz⟩ := hh.choice
  obtain ⟨T,hT⟩ := hz.choice
  have hf : Tendsto Prod.fst (l:Filter (Coeff × Space)) (𝓝 f) := continuousAt_fst.tendsto.mono_left hl
  have hp : Tendsto Prod.snd (l:Filter (Coeff × Space)) (𝓝 p) := continuousAt_snd.tendsto.mono_left hl
  have hz := hT.mono fun _ h => h.1
  have hd : ∀ᶠ n in (l:Filter (Coeff × Space)), T n∈Icc 0 D := by
    filter_upwards [hT,hf.eventually hD] with n ht hb
    exact ⟨ht.1.pos.le,(hb _ _ ht.1 ht.2.2.2 ht.2.1).le⟩
  obtain ⟨x,hx,hx'⟩ := Solution.extract (hz.mono fun _ h => h.toTrajectory.solution) hf
  have h₀ : x 0=p := tendsto_nhds_unique (hx' 0) (hp.congr' (hT.mono fun _ h => h.2.2.1.symm))
  have hm := not_stationary_local (fun hv => simple_coordinates h₁ h₂ ⟨hx.mem 0,hv⟩ (by rwa [h₀])) hf hz (hd.mono fun _ h => h.2) hx hx'
  obtain ⟨P,hP⟩ := closed_of_limit hf hz hd hm hx'
  exact hn ⟨x,P,hP,h₀⟩

end Chambers.Limit.Inlet
