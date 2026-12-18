import RootSolve261

/-! Connected germs obtained by prescribing an ordered list of roots. -/
open Function Filter Set
open scoped Topology
noncomputable section
namespace Chambers.RootsChart
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

theorem germ {H : X × Y → Z} {G : X → X} {x : X} {C : Set Y} {S : Set X}
    (h : ContDiffAt ℝ 1 H (x,0)) (h₀ : H (x,0)=0)
    (hr : Surjective (fderiv ℝ (fun z => H (z,0)) x))
    (hg : ContDiffAt ℝ 1 G x) (he : G x=x) (hc : Convex ℝ C) (hs : x ∈ closure S)
    (hforward : ∀ᶠ v in 𝓝 (x,(0:Y)), v.2 ∈ C → H v=0 → G v.1 ∈ S)
    (hback : ∀ U ∈ 𝓝 (x,(0:Y)), ∀ᶠ z in 𝓝 x, z ∈ S →
      G z=z ∧ ∃ r ∈ C, (z,r) ∈ U ∧ H (z,r)=0) : PathGerm S x := by
  obtain ⟨L,hL,hL',hF⟩ := solve h h₀ hr
  let A := G ∘ L
  have ha : ContDiffAt ℝ 1 A (x,0) := by rw [←hL] at hg; exact hg.comp _ hL'
  have ha' : A (x,0) = x := by simp [A,hL,he]
  have ht : Tendsto (fun v => (L v,v.2)) (𝓝 (x,0)) (𝓝 (x,0)) := by
    simpa [hL] using (hL'.continuousAt.prodMk continuousAt_snd).tendsto
  refine ⟨hs,fun W hW => ?_⟩
  have hb : ∀ᶠ v in 𝓝 (x,(0:Y)), ContinuousAt A v ∧ A v ∈ W ∧
      (v.2 ∈ C → A v ∈ S) ∧ (H v=0 → L v=v.1) := by
    filter_upwards [ha.eventually (by simp),ha.continuousAt.tendsto (ha'.symm ▸ hW),
      hF,ht.eventually hforward] with v hv hw hh hf
    exact ⟨hv.continuousAt,hw,fun hr => hf hr hh.1,hh.2⟩
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hb
  let U := Metric.ball (x,(0:Y)) r
  let K := U ∩ (univ ×ˢ C)
  have hc' : Convex ℝ K := (convex_ball _ _).inter (convex_univ.prod hc)
  have hAK : ContinuousOn A K := fun _ hz => (hr' hz.1).1.continuousWithinAt
  have hsub : A '' K ⊆ S ∩ W := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨(hr' hv.1).2.2.1 hv.2.2,(hr' hv.1).2.1⟩
  let V := {z | z ∈ S → G z=z ∧ ∃ r ∈ C, (z,r) ∈ U ∧ H (z,r)=0}
  refine ⟨V,hback U (Metric.ball_mem_nhds _ hr),?_⟩
  have lift (z) (hz : z ∈ S ∩ V) : ∃ v ∈ K, A v=z := by
    obtain ⟨he,s,hs,hu,hv⟩ := hz.2 hz.1
    exact ⟨(z,s),⟨hu,mem_univ _,hs⟩,(congrArg G ((hr' hu).2.2.2 hv)).trans he⟩
  intro p hp q hq
  obtain ⟨u,hu,he₁⟩ := lift p hp
  obtain ⟨v,hv,he₂⟩ := lift q hq
  rw [←he₁,←he₂]
  exact (((hc'.isPathConnected ⟨u,hu⟩).joinedIn _ hu _ hv).map hAK).mono hsub

abbrev Sites (n : ℕ) := Fin n → ℝ

def ordered (n : ℕ) : Set (Sites n) := {z | StrictMono z ∧ ∀ i, 0 < z i}

theorem convex_ordered (n : ℕ) : Convex ℝ (ordered n) := by
  intro x hx y hy a b ha hb he
  have inc {p q r s : ℝ} (h₁ : p < q) (h₂ : r < s) : a*p+b*r < a*q+b*s := by
    rcases ha.eq_or_lt with h | h
    · have h' : 0 < b := by linarith
      exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h₁.le ha) (mul_lt_mul_of_pos_left h₂ h')
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₁ h) (mul_le_mul_of_nonneg_left h₂.le hb)
  refine ⟨fun i j hij => inc (hx.1 hij) (hy.1 hij),?_⟩
  intro i
  simpa using inc (hx.2 i) (hy.2 i)

end Chambers.RootsChart
