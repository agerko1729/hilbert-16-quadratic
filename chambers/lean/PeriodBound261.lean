import Exit261

/-! Diverging least periods force a directed circuit, even when
the fields along the approximating family are not regular. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Limit

theorem cycle_of_next {f : Coeff} {S : Set Space} (hS : S.Finite) (hne : S.Nonempty)
    (hn : ∀ a ∈ S, ∃ b ∈ S, edge f a b) : circuit f := by
  let : Finite S := hS.to_subtype
  have hh (a : S) : ∃ b : S, edge f a b := by
    obtain ⟨b,hb,he⟩ := hn _ a.property
    exact ⟨⟨b,hb⟩,he⟩
  choose next hnext using hh
  obtain ⟨a,ha⟩ := hne
  let z (n : ℕ) := next^[n] ⟨a,ha⟩
  have hs (n : ℕ) : edge f (z n) (z (n+1)) := by
    simp only [z,iterate_succ_apply']
    exact hnext _
  have hr (m n : ℕ) (h : m < n) : Relation.TransGen (edge f) (z m) (z n) := by
    induction n with
    | zero => omega
    | succ n ih =>
      rcases (Nat.le_of_lt_succ h).eq_or_lt with he|he
      · subst n; exact .single (hs m)
      · exact (ih he).tail (hs n)
  obtain ⟨m,n,hmn,h⟩ := Finite.exists_ne_map_eq_of_infinite z
  rcases lt_or_gt_of_ne hmn with h'|h'
  · exact ⟨z n,h ▸ hr m n h'⟩
  · exact ⟨z n,h ▸ hr n m h'⟩

theorem cycle_of_local_limits {f : Coeff} {P : (ℝ → Space) → Prop}
    (hfin : (fixed f).Finite)
    (hlocal : ∀ x, P x → ∀ p ∈ fixed f, Tendsto x atTop (𝓝 p) → Nonempty (Local.Coordinates f p))
    (hend : ∀ x, P x → ∃ p ∈ fixed f, Tendsto x atTop (𝓝 p))
    (succ : ∀ x, P x → ∀ p ∈ fixed f, Tendsto x atTop (𝓝 p) →
      ∃ y, P y ∧ Trajectory f y ∧ Tendsto y atBot (𝓝 p))
    (hinit : ∃ x, P x) : circuit f := by
  let S := {p ∈ fixed f | ∃ x, P x ∧ Trajectory f x ∧ Tendsto x atTop (𝓝 p)}
  have forward (p) (hp : p ∈ fixed f) (x) (hx : P x)
      (hx' : Tendsto x atTop (𝓝 p)) :
      ∃ q ∈ S, ∃ y, Trajectory f y ∧ Tendsto y atBot (𝓝 p) ∧ Tendsto y atTop (𝓝 q) := by
    obtain ⟨y,hy,hy',hy₀⟩ := succ x hx p hp hx'
    obtain ⟨q,hq,hy₁⟩ := hend _ hy
    exact ⟨q,⟨hq,y,hy,hy',hy₁⟩,y,hy',hy₀,hy₁⟩
  have hsad (p) (hp : p ∈ S) : saddle f p := by
    obtain ⟨hp,x,hx,hx',hx₁⟩ := hp
    obtain ⟨C⟩ := hlocal x hx p hp hx₁
    obtain ⟨q,_,y,hy,hy₀,_⟩ := forward p hp x hx hx₁
    exact Local.saddle_of_both C hp.2 hx' hy hx₁ hy₀
  apply cycle_of_next (S:=S) (hfin.subset (fun _ h => h.1))
  · obtain ⟨x,hx'⟩ := hinit
    obtain ⟨p,hp,hp'⟩ := hend _ hx'
    obtain ⟨q,hq,_⟩ := forward p hp x hx' hp'
    exact ⟨q,hq⟩
  · intro p hp
    obtain ⟨x,hx,_,hx₁⟩ := hp.2
    obtain ⟨q,hq,h⟩ := forward p hp.1 x hx hx₁
    exact ⟨q,hq,hsad p hp,hsad q hq,h⟩

theorem cycle_of_limits {f : Coeff} {P : (ℝ → Space) → Prop}
    (h₁ : ¬badFinite f) (h₂ : ¬badInfinity f)
    (hend : ∀ x, P x → ∃ p ∈ fixed f, Tendsto x atTop (𝓝 p))
    (succ : ∀ x, P x → ∀ p ∈ fixed f, Tendsto x atTop (𝓝 p) →
      ∃ y, P y ∧ Trajectory f y ∧ Tendsto y atBot (𝓝 p))
    (hinit : ∃ x, P x) : circuit f := by
  exact cycle_of_local_limits (finite_fixed h₁ h₂) (fun _ _ _ hp _ => Local.coordinates h₁ h₂ hp)
    hend succ hinit

theorem circuit_of_long {ι : Type*} {l : Ultrafilter ι} {f : Coeff} {F : ι → Coeff}
    {T : ι → ℝ} (h₁ : ¬badFinite f) (h₂ : ¬badInfinity f)
    (hf : Tendsto F l (𝓝 f)) (ht : Tendsto T l atTop)
    (hz : ∀ᶠ n in (l:Filter ι), ∃ z, ClosedOrbit (F n) z (T n)) : circuit f := by
  apply cycle_of_limits (P:=limitOrbit l F T) h₁ h₂
    (fun _ h => (h.ends hf ht (finite_fixed h₁ h₂)).2)
    (fun _ hx _ hp h => successor h₁ h₂ hf ht hx hp h)
  obtain ⟨z,hz⟩ := hz.choice
  obtain ⟨x,_,hx⟩ := Solution.extract (hz.mono fun _ h => h.toTrajectory.solution) hf
  exact ⟨x,z,hz,hx⟩

/-- Local upper bound on the least period in compactified time. -/
theorem local_period_bound {f : Coeff} (h₁ : ¬badFinite f) (h₂ : ¬badInfinity f)
    (hc : ¬circuit f) : ∃ D : ℝ, ∀ᶠ g in 𝓝 f, ∀ z T, ClosedOrbit g z T → T < D := by
  have h : ∀ᶠ a : Coeff × ℝ in (𝓝 f ×ˢ atTop), ¬ ∃ z, ClosedOrbit a.1 z a.2 := by
    apply Filter.mem_iff_ultrafilter.mpr
    intro l hl
    exact Ultrafilter.eventually_not.mpr (fun hh => hc
      (circuit_of_long h₁ h₂ (tendsto_fst.mono_left hl) (tendsto_snd.mono_left hl) hh))
  obtain ⟨P,hP,Q,hQ,h⟩ := eventually_prod_iff.mp h
  obtain ⟨D,hD⟩ := eventually_atTop.mp hQ
  refine ⟨D,hP.mono (fun g hg z T hz => ?_)⟩
  exact lt_of_not_ge fun he => h hg (hD T he) ⟨z,hz⟩

end Chambers.Limit
