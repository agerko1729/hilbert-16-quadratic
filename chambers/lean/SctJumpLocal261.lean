import SctJumpRoof261

/-! Localized period and connectivity estimates
    need simplicity only on the relevant roof. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Limit
variable {ι : Type*} {l : Ultrafilter ι} {f : Coeff} {F : ι → Coeff} {T : ι → ℝ}
  {x : ℝ → Space} {p : Space} {S : Set Space} {P : ι→Plane}
structure LocalUpper (f : Coeff) (S : Set Space) : Prop where
  finite : (fixed f).Finite
  localizes : ∀ p∈fixed f,p∈S → ¬weak f p → Nonempty (Local.Coordinates f p)

theorem well_upper {v : Sct.Jump.Site} (h : Sct.Jump.Well (Sct.Jump.decode v)) :
    LocalUpper (Sct.Jump.F v) Sct.Jump.roof:=by
  have hi:=Sct.Jump.infinite_good h.mode
  refine ⟨cardinal_fixed (Sct.Jump.few h.mode) hi,?_⟩
  intro p hp hS hn
  rcases hp.1.2.eq_or_lt with he|hw
  · have hh : p = (p.1,0) := Prod.ext rfl he.symm
    rw [hh] at hp ⊢
    exact Local.equator hi hp
  · have hm : 0≤(affine p).2:=div_nonneg hS hw.le
    exact Local.interior_of_hyp hp (h.top (finite_zero hw.ne' hp.2).2 hm) (fun h e=>hn ⟨hp,hw,h,e⟩) hw

theorem local_long (hs : LocalUpper f S) (hc : IsClosed S)
    (hf : Tendsto F l (𝓝 f)) (ht : Tendsto T l atTop)
    (hz : ∀ᶠ n in (l:Filter ι), ∃ z, ClosedOrbit (F n) z (T n) ∧ ∀ t,z t∈S) :
    ∃ N : Network f, N.knots⊆S := by
  have hfin := hs.finite
  have hreg x (hx : limitWithin l F T S x) p (hp : p ∈ fixed f)
      (h : Tendsto x atTop (𝓝 p)) : Nonempty (Local.Coordinates f p) :=
    hs.localizes p hp (hc.mem_of_tendsto h (Eventually.of_forall (hx.stays hc))) (fun e => long_nonfocal hf ht hx.toOrbit h e.focus)
  refine upper_limits (P:=limitWithin l F T S) hfin hreg
    (fun _ h => (h.toOrbit.ends hf ht hfin).2)
    (fun x hx p hp h => successor_within hfin (hreg x hx p hp h).some hf ht hx h)
    ?_ hc (fun _ h => h.stays hc)
  obtain ⟨z,hz⟩ := hz.choice
  obtain ⟨x,_,hx⟩ := Solution.extract (hz.mono fun _ h => h.1.toTrajectory.solution) hf
  exact ⟨x,z,hz,hx⟩

theorem local_period (h₁ : LocalUpper f S)
    (hS : IsClosed S) (hc : ¬∃ N : Network f, N.knots⊆S) :
    ∃ D : ℝ, ∀ᶠ g in 𝓝 f, ∀ z T, ClosedOrbit g z T → (∀ t,z t∈S) → T < D := by
  have h : ∀ᶠ a : Coeff × ℝ in (𝓝 f ×ˢ atTop), ¬ ∃ z, ClosedOrbit a.1 z a.2 ∧ ∀ t,z t∈S := by
    apply Filter.mem_iff_ultrafilter.mpr
    intro l hl
    exact Ultrafilter.eventually_not.mpr (fun hh => hc
      (local_long h₁ hS (tendsto_fst.mono_left hl) (tendsto_snd.mono_left hl) hh))
  obtain ⟨P,hP,Q,hQ,h⟩ := eventually_prod_iff.mp h
  obtain ⟨D,hD⟩ := eventually_atTop.mp hQ
  refine ⟨D,hP.mono (fun g hg z T hz hv => ?_)⟩
  exact lt_of_not_ge fun he => h hg (hD T he) ⟨z,hz,hv⟩

theorem local_periodic {S : Set Space} (hS : IsClosed S) (hf : Tendsto F l (𝓝 f)) (hs : LocalUpper f S)
    (hc : ¬∃ N : Network f, N.knots⊆S)
    (hp : ∀ᶠ i in (l:Filter ι), ∃ G, (field (F i)).PeriodicOrbit G ∧ P i∈G ∧ Lift.up '' G⊆S) :
    ∃ m, Tendsto P l (𝓝 m) ∧ ((vel f m=0 ∧ tr f m=0) ∨
      ∃ G, (field f).PeriodicOrbit G ∧ m∈G) := by
  have he : ∀ᶠ i in (l:Filter ι), ∃ z T, ClosedOrbit (F i) z T ∧ z 0=Lift.up (P i) ∧ ∀ t, z t∈S := by
    filter_upwards [hp] with i hh
    obtain ⟨G,hG,hP,hg⟩ := hh
    obtain ⟨z,T,hz,hr⟩ := Lift.of_periodic hG
    have hv : Lift.up (P i) ∈ range z := by rw [hr]; exact mem_image_of_mem _ hP
    obtain ⟨t,ht⟩ := hv
    refine ⟨_,T,hz.shift t,by simpa using ht,fun s => hg ?_⟩
    rw [←hr];exact mem_range_self _
  obtain ⟨z,hz⟩ := he.choice
  obtain ⟨T,hT⟩ := hz.choice
  obtain ⟨D,hD⟩ := local_period hs hS hc
  have hc' := hT.mono (fun _ h => h.1)
  have hb : ∀ᶠ i in (l:Filter ι), T i∈Icc 0 D := by
    filter_upwards [hT,hf.eventually hD] with i h h' using ⟨h.1.pos.le,(h' _ _ h.1 h.2.2).le⟩
  obtain ⟨x,hx,hx'⟩ := Solution.extract (hc'.mono fun _ h => h.toTrajectory.solution) hf
  have hr (he : 0<(x 0).2) : Tendsto P l (𝓝 (affine (x 0))) := by
    refine ((Ridge.affine_cont he).tendsto.comp (hx' 0)).congr' ?_
    filter_upwards [hT] with i hi
    simp only [Function.comp_apply,hi.2.1,Lift.affine_up]
  by_cases he : weak f (x 0)
  · exact ⟨_,hr he.2.1,.inl ⟨(finite_zero he.2.1.ne' he.1.2).2,he.2.2.2⟩⟩
  have hzS:=hS.mem_of_tendsto (hx' 0) (hT.mono fun _ hn=>hn.2.2 0)
  have hm := not_stationary_local (fun h => hs.localizes _ ⟨hx.mem 0,h⟩ hzS he)
    hf hc' (hb.mono fun _ h => h.2) hx hx'
  obtain ⟨_,hP⟩ := closed_of_limit hf hc' hb hm hx'
  exact ⟨_,hr (hP.interior 0),.inr ⟨_,hP.projects,mem_range_self 0⟩⟩

theorem local_circuit (h₁ : LocalUpper f S) (hS : IsClosed S)
    (hT : ∀ᶠ n in (l:Filter ι),∀ z,connection (F n) z → ∀ t,z t∈S)
    (hf : Tendsto F l (𝓝 f)) (hc : ∀ᶠ n in (l:Filter ι), circuit (F n)) :
    circuit f := by
  have hfin := h₁.finite
  have hl x (hx : limiting l F x) : ∀ t,x t∈S:=by
    obtain ⟨z,hz,ht⟩:=hx
    exact fun t=>hS.mem_of_tendsto (ht t) ((hT.and hz).mono fun _ h=>h.1 _ h.2 t)
  have hreg x (hx : limiting l F x) p (hp : p ∈ fixed f)
      (h : Tendsto x atTop (𝓝 p)) : Nonempty (Local.Coordinates f p) :=
    h₁.localizes p hp (hS.mem_of_tendsto h (Eventually.of_forall (hl x hx))) (fun e => track_nonfocal hf hx h e.focus)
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

end Chambers.Limit
