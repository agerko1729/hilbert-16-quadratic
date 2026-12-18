import AscendBasinFixed261

/-! Period bounds restricted to the upper half of the disk
remain valid at a passive affine collision. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Limit

def SimpleUp (f : Coeff) := ∀ p,vel f p=0 → 0≤p.2 → det f p≠0
def Above (f : Coeff) := ∀ z T, ClosedOrbit f z T → ∀ t,0≤(z t).1.2

theorem upper_coordinates {f : Coeff} {p : Space} (hs : SimpleUp f) (hy : 0≤p.1.2) (hi : ¬badInfinity f)
    (hp : p ∈ fixed f) (hn : ¬ weak f p) : Nonempty (Local.Coordinates f p) := by
  rcases hp.1.2.eq_or_lt with he|hw
  · have h : p = (p.1,0) := Prod.ext rfl he.symm
    rw [h] at hp ⊢
    exact Local.equator hi hp
  · exact Local.interior_of_hyp hp (hs _ (finite_zero hw.ne' hp.2).2 (div_nonneg hy hw.le)) (fun h e => hn ⟨hp,hw,h,e⟩) hw

variable {ι : Type*} {l : Ultrafilter ι} {f : Coeff} {F : ι → Coeff}
  {T : ι → ℝ} {z : ι → ℝ → Space} {x : ℝ → Space} {p : Space}

theorem limit_above (hx : limitOrbit l F T x) (h : ∀ᶠ i in (l:Filter ι), Above (F i)) (t : ℝ) :
    0≤(x t).1.2 := by
  obtain ⟨z,hz,hh⟩ := hx
  apply ge_of_tendsto (hh t).fst_nhds.snd_nhds
  filter_upwards [h,hz] with i hi hz using hi _ _ hz t

theorem upper_long_circuit (hfin : (fixed f).Finite) (hs : SimpleUp f)
    (hpos : ∀ᶠ n in (l:Filter ι), Above (F n)) (hi : ¬badInfinity f)
    (hf : Tendsto F l (𝓝 f)) (ht : Tendsto T l atTop)
    (hz : ∀ᶠ n in (l:Filter ι), ∃ z, ClosedOrbit (F n) z (T n)) : circuit f := by
  have hreg x (hx : limitOrbit l F T x) p (hp : p ∈ fixed f)
      (h : Tendsto x atTop (𝓝 p)) : Nonempty (Local.Coordinates f p) :=
    upper_coordinates hs (ge_of_tendsto h.fst_nhds.snd_nhds
      (Eventually.of_forall fun t => limit_above hx hpos t)) hi hp (fun e => long_nonfocal hf ht hx h e.focus)
  apply cycle_of_local_limits (P:=limitOrbit l F T) hfin hreg
    (fun _ h => (h.ends hf ht hfin).2)
    (fun x hx p hp h => successor_local hfin (hreg x hx p hp h).some hf ht hx h)
  obtain ⟨z,hz⟩ := hz.choice
  obtain ⟨x,_,hx⟩ := Solution.extract (hz.mono fun _ h => h.toTrajectory.solution) hf
  exact ⟨x,z,hz,hx⟩

/-- Local upper bound on the least period in compactified time. -/
theorem upper_period_bound {f : Coeff} (hfin : (fixed f).Finite) (h₁ : SimpleUp f) (h₂ : ¬badInfinity f)
    (hc : ¬circuit f) : ∃ D : ℝ, ∀ᶠ g in 𝓝 f, Above g → ∀ z T, ClosedOrbit g z T → T < D := by
  have h : ∀ᶠ a : Coeff × ℝ in (𝓝 f ×ˢ atTop), ¬ (Above a.1 ∧ ∃ z, ClosedOrbit a.1 z a.2) := by
    apply Filter.mem_iff_ultrafilter.mpr
    intro l hl
    exact Ultrafilter.eventually_not.mpr (fun hh => hc
      (upper_long_circuit hfin h₁ (hh.mono fun _ h => h.1) h₂ (tendsto_fst.mono_left hl) (tendsto_snd.mono_left hl)
        (hh.mono fun _ h => h.2)))
  obtain ⟨P,hP,Q,hQ,h⟩ := eventually_prod_iff.mp h
  obtain ⟨D,hD⟩ := eventually_atTop.mp hQ
  refine ⟨D,hP.mono (fun g hg ha z T hz => ?_)⟩
  exact lt_of_not_ge fun he => h hg (hD T he) ⟨ha,z,hz⟩

theorem upper_point {P : ι → Plane} (hf : Tendsto F l (𝓝 f)) (hs : SimpleUp f)
    (hfin : (fixed f).Finite) (hpos : ∀ᶠ n in (l:Filter ι), Above (F n))
    (hi : ¬badInfinity f) (hc : ¬circuit f)
    (hp : ∀ᶠ i in (l:Filter ι), ∃ G, (field (F i)).PeriodicOrbit G ∧ P i∈G) :
    ∃ m, Tendsto P l (𝓝 m) ∧ ((vel f m=0 ∧ tr f m=0) ∨
      ∃ G, (field f).PeriodicOrbit G ∧ m∈G) := by
  have he : ∀ᶠ i in (l:Filter ι), ∃ z T, ClosedOrbit (F i) z T ∧ z 0=Lift.up (P i) := by
    filter_upwards [hp] with i hh
    obtain ⟨G,hG,hP⟩ := hh
    obtain ⟨z,T,hz,hr⟩ := Lift.of_periodic hG
    have hv : Lift.up (P i) ∈ range z := by rw [hr]; exact mem_image_of_mem _ hP
    obtain ⟨t,ht⟩ := hv
    exact ⟨_,T,hz.shift t,by simpa using ht⟩
  obtain ⟨z,hz⟩ := he.choice
  obtain ⟨T,hT⟩ := hz.choice
  obtain ⟨D,hD⟩ := upper_period_bound hfin hs hi hc
  have hc' := hT.mono (fun _ h => h.1)
  have hb : ∀ᶠ i in (l:Filter ι), T i∈Icc 0 D := by
    filter_upwards [hc',hf.eventually hD,hpos] with i h h' hp using ⟨h.pos.le,(h' hp _ _ h).le⟩
  obtain ⟨x,hx,hx'⟩ := Solution.extract (hc'.mono fun _ h => h.toTrajectory.solution) hf
  have hr (he : 0<(x 0).2) : Tendsto P l (𝓝 (affine (x 0))) := by
    refine ((Ridge.affine_cont he).tendsto.comp (hx' 0)).congr' ?_
    filter_upwards [hT] with i hi
    simp only [Function.comp_apply,hi.2,Lift.affine_up]
  by_cases he : weak f (x 0)
  · exact ⟨_,hr he.2.1,.inl ⟨(finite_zero he.2.1.ne' he.1.2).2,he.2.2.2⟩⟩
  have hm := not_stationary_local (fun h => upper_coordinates hs (limit_above ⟨z,hc',hx'⟩ hpos 0) hi ⟨hx.mem 0,h⟩ he)
    hf hc' (hb.mono fun _ h => h.2) hx hx'
  obtain ⟨_,hP⟩ := closed_of_limit hf hc' hb hm hx'
  exact ⟨_,hr (hP.interior 0),.inr ⟨_,hP.projects,mem_range_self 0⟩⟩

end Chambers.Limit
