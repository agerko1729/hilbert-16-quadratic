import FocalExit261
import ClosedEvents261

/-! A weak focus permits small cycles, but cannot be a limit of
circuit arcs or of orbits of diverging least period. Thus controlling
orbits away from weak foci requires only simple equilibria at finite
distance. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Limit

def weak (f : Coeff) (p : Space) : Prop :=
  p ∈ fixed f ∧ 0 < p.2 ∧ 0 < det f (affine p) ∧ tr f (affine p) = 0

theorem weak.focus {f : Coeff} {p : Space} (h : weak f p) : Angle.focus f p :=
  ⟨h.1,h.2.1,by rw [h.2.2.2]; linarith [h.2.2.1]⟩

theorem simple_coordinates {f : Coeff} {p : Space} (hs : SimpleZeros f) (hi : ¬badInfinity f)
    (hp : p ∈ fixed f) (hn : ¬ weak f p) : Nonempty (Local.Coordinates f p) := by
  rcases hp.1.2.eq_or_lt with he|hw
  · have h : p = (p.1,0) := Prod.ext rfl he.symm
    rw [h] at hp ⊢
    exact Local.equator hi hp
  · exact Local.interior_of_hyp hp (hs _ (finite_zero hw.ne' hp.2).2) (fun h e => hn ⟨hp,hw,h,e⟩) hw

variable {ι : Type*} {l : Ultrafilter ι} {f : Coeff} {F : ι → Coeff}
  {T : ι → ℝ} {z : ι → ℝ → Space} {x : ℝ → Space} {p : Space}

theorem long_nonfocal (hf : Tendsto F l (𝓝 f)) (ht : Tendsto T l atTop)
    (hx : limitOrbit l F T x) (hp : Tendsto x atTop (𝓝 p)) : ¬ Angle.focus f p := by
  obtain ⟨z,hz,hx⟩ := hx
  apply Angle.no_focal_end hf (hz.mono fun _ h => h.toTrajectory) hx _ hp
  intro K
  filter_upwards [hz,ht.eventually (eventually_ge_atTop K)] with n h h' using Angle.sparse_long h h'

theorem track_nonfocal (hf : Tendsto F l (𝓝 f)) (hx : limiting l F x)
    (hp : Tendsto x atTop (𝓝 p)) : ¬Angle.focus f p := by
  obtain ⟨z,hz,hx⟩ := hx
  exact Angle.no_focal_end hf (hz.mono fun _ h => h.trajectory) hx
    (fun K => hz.mono fun _ h => Angle.sparse_track h K) hp

theorem simple_long_circuit (hs : SimpleZeros f) (hi : ¬badInfinity f)
    (hf : Tendsto F l (𝓝 f)) (ht : Tendsto T l atTop)
    (hz : ∀ᶠ n in (l:Filter ι), ∃ z, ClosedOrbit (F n) z (T n)) : circuit f := by
  have hfin := simple_finite_fixed hs hi
  have hreg x (hx : limitOrbit l F T x) p (hp : p ∈ fixed f)
      (h : Tendsto x atTop (𝓝 p)) : Nonempty (Local.Coordinates f p) :=
    simple_coordinates hs hi hp (fun e => long_nonfocal hf ht hx h e.focus)
  apply cycle_of_local_limits (P:=limitOrbit l F T) hfin hreg
    (fun _ h => (h.ends hf ht hfin).2)
    (fun x hx p hp h => successor_local hfin (hreg x hx p hp h).some hf ht hx h)
  obtain ⟨z,hz⟩ := hz.choice
  obtain ⟨x,_,hx⟩ := Solution.extract (hz.mono fun _ h => h.toTrajectory.solution) hf
  exact ⟨x,z,hz,hx⟩

/-- Local upper bound on the least period in compactified time. -/
theorem simple_period_bound {f : Coeff} (h₁ : SimpleZeros f) (h₂ : ¬badInfinity f)
    (hc : ¬circuit f) : ∃ D : ℝ, ∀ᶠ g in 𝓝 f, ∀ z T, ClosedOrbit g z T → T < D := by
  have h : ∀ᶠ a : Coeff × ℝ in (𝓝 f ×ˢ atTop), ¬ ∃ z, ClosedOrbit a.1 z a.2 := by
    apply Filter.mem_iff_ultrafilter.mpr
    intro l hl
    exact Ultrafilter.eventually_not.mpr (fun hh => hc
      (simple_long_circuit h₁ h₂ (tendsto_fst.mono_left hl) (tendsto_snd.mono_left hl) hh))
  obtain ⟨P,hP,Q,hQ,h⟩ := eventually_prod_iff.mp h
  obtain ⟨D,hD⟩ := eventually_atTop.mp hQ
  refine ⟨D,hP.mono (fun g hg z T hz => ?_)⟩
  exact lt_of_not_ge fun he => h hg (hD T he) ⟨z,hz⟩

theorem simple_circuit_limit {ι : Type*} {l : Ultrafilter ι} {f : Coeff} {F : ι → Coeff}
    (h₁ : SimpleZeros f) (h₂ : ¬badInfinity f)
    (hf : Tendsto F l (𝓝 f)) (hc : ∀ᶠ n in (l:Filter ι), circuit (F n)) :
    circuit f := by
  have hfin := simple_finite_fixed h₁ h₂
  have hreg x (hx : limiting l F x) p (hp : p ∈ fixed f)
      (h : Tendsto x atTop (𝓝 p)) : Nonempty (Local.Coordinates f p) :=
    simple_coordinates h₁ h₂ hp (fun e => track_nonfocal hf hx h e.focus)
  apply cycle_of_local_limits (P:=limiting l F) hfin hreg
    (fun _ h => (h.ends hf hfin).2)
    (fun x hx p hp h => successor_connection_local hfin (hreg x hx p hp h).some hf hx h)
  have hh : ∀ᶠ n in (l:Filter ι), ∃ z, connection (F n) z := by
    filter_upwards [hc] with n hn
    obtain ⟨N⟩ := network_of_circuit hn
    obtain ⟨p,hp⟩ := N.inhabit
    obtain ⟨q,z,hz⟩ := N.leaves hp
    exact ⟨z,N,p,q,hz⟩
  obtain ⟨z,hz⟩ := hh.choice
  obtain ⟨x,_,hx⟩ := Solution.extract (hz.mono fun _ h => h.trajectory.solution) hf
  exact ⟨x,z,hz,hx⟩

theorem simple_no_circuit {f : Coeff} (h₁ : SimpleZeros f) (h₂ : ¬badInfinity f)
    (hc : ¬circuit f) : ∀ᶠ g in 𝓝 f, ¬circuit g := by
  apply Filter.mem_iff_ultrafilter.mpr
  intro l hl
  exact Ultrafilter.eventually_not.mpr (fun hh => hc
    (simple_circuit_limit h₁ h₂ (tendsto_id.mono_left hl) hh))

/-- Quantify the two possible behaviors of every nearby periodic
trajectory. The weak-focus neighborhoods are independent. -/
theorem simple_capture (hs : SimpleZeros f) (hi : ¬badInfinity f) (hc : ¬circuit f)
    {S : Set Space} (hS : ∀ z T, ClosedOrbit f z T → ∃ t, S ∈ 𝓝 (z t))
    {W : Space → Set Space} (hW : ∀ p, weak f p → W p ∈ 𝓝 p) :
    ∀ᶠ g in 𝓝 f, ∀ z T, ClosedOrbit g z T →
      (∃ t, z t ∈ S) ∨ (∃ p, weak f p ∧ range z ⊆ W p) := by
  obtain ⟨D,hD⟩ := simple_period_bound hs hi hc
  apply Filter.mem_iff_ultrafilter.mpr
  intro l hl
  by_contra hn
  change ¬ ∀ᶠ g in (l:Filter Coeff), ∀ z T, ClosedOrbit g z T →
      (∃ t, z t ∈ S) ∨ (∃ p, weak f p ∧ range z ⊆ W p) at hn
  have hh := Ultrafilter.eventually_not.mpr hn
  push Not at hh
  obtain ⟨z,hz⟩ := hh.choice
  obtain ⟨T,hT⟩ := hz.choice
  have hf := tendsto_id.mono_left hl
  have hc' := hT.mono (fun _ h => h.1)
  have hb : ∀ᶠ g in (l:Filter Coeff), T g ∈ Icc 0 D := by
    filter_upwards [hc',hD.filter_mono hl] with g h h' using ⟨h.pos.le,(h' _ _ h).le⟩
  obtain ⟨x,hx,hx'⟩ := Solution.extract (hc'.mono fun _ h => h.toTrajectory.solution) hf
  by_cases he : weak f (x 0)
  · have ht (t) : W (x 0) ∈ 𝓝 (x t) := by
      rw [congrFun (hx.const_of_zero he.1.2) t]
      exact hW _ he
    obtain ⟨g,hg,hg'⟩ := (hT.and (inside hf hc' (hb.mono fun _ h => h.2) hx' ht)).exists
    exact hg.2.2 _ he hg'
  have hm := not_stationary_local (fun h => simple_coordinates hs hi ⟨hx.mem 0,h⟩ he)
    hf hc' (hb.mono fun _ h => h.2) hx hx'
  obtain ⟨P,hP⟩ := closed_of_limit hf hc' hb hm hx'
  obtain ⟨t,ht⟩ := hS _ _ hP
  obtain ⟨g,hg,hg'⟩ := (hT.and ((hx' t).eventually ht)).exists
  exact hg.2.1 t hg'

end Chambers.Limit
