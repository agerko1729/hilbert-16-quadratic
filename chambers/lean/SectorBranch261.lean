import Sector261

/-! An invariant of components with an occupied clockwise mark.
Finite simple equilibria follow their unique local branches. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sector
open Chambers.Affine
variable {f : Coeff} {m : Plane} {σ : ℝ} {Q : ℕ∞ × ℕ∞ → Prop}

def detects (P : Pairing → Prop) (f : Coeff) (m : Plane) :=
  ∃ a ∈ zeros f, ∃ b ∈ zeros f, a ≠ m ∧ b ≠ m ∧ P (f,m,a,b)

theorem persists {P : Pairing → Prop} (hi : ¬badInfinity f) (hf : SimpleZeros f) (hm : m ∈ zeros f)
    (hP : ∀ a ∈ zeros f, ∀ b ∈ zeros f, a ≠ m → b ≠ m →
      ∀ᶠ w : Pairing in 𝓝 (f,m,a,b), P w ↔ P (f,m,a,b)) :
    ∀ᶠ w : Coeff × Plane in 𝓝 (f,m),
      vel w.1 w.2 = 0 → (detects P w.1 w.2 ↔ detects P f m) := by
  have hl := leading_of_good_infinity hi
  have hfin := Zeros.finite hl hf
  obtain ⟨B,hB,hbij⟩ := Zeros.exists_bijections hl hf
  have ht (a) (ha : a ∈ zeros f) : Tendsto (B a) (𝓝 f) (𝓝 a) :=
    by simpa only [(hB a ha).start] using (hB a ha).continuous.tendsto
  have he : ∀ᶠ g in 𝓝 f, ∀ a ∈ zeros f, ∀ b ∈ zeros f, a ≠ m → b ≠ m →
      (P (g,B m g,B a g,B b g) ↔ P (f,m,a,b)) := by
    apply hfin.eventually_all.mpr; intro a ha
    apply hfin.eventually_all.mpr; intro b hb
    by_cases h₁ : a = m
    · exact Eventually.of_forall fun _ hn => (hn h₁).elim
    by_cases h₂ : b = m
    · exact Eventually.of_forall fun _ _ hn => (hn h₂).elim
    have hh := tendsto_id.prodMk_nhds ((ht m hm).prodMk_nhds ((ht a ha).prodMk_nhds (ht b hb)))
    exact (hh.eventually (hP a ha b hb h₁ h₂)).mono (fun _ he _ _ => he)
  filter_upwards [(continuous_fst.tendsto (f,m)).eventually (hbij.and he),
    (hB m hm).unique] with w hw hx hy
  obtain ⟨hd,he⟩ := hw
  rw [←hx hy]
  have hn (a) (ha : a ∈ zeros f) : B a w.1 ≠ B m w.1 ↔ a ≠ m :=
    ⟨fun h e => h (by rw [e]),fun h e => h (hd.2.1 ha hm e)⟩
  constructor
  · rintro ⟨a,ha,b,hb,h₁,h₂,h₃⟩
    obtain ⟨u,hu,rfl⟩ := hd.2.2 ha
    obtain ⟨v,hv,rfl⟩ := hd.2.2 hb
    have hu' := (hn u hu).1 h₁
    have hv' := (hn v hv).1 h₂
    exact ⟨u,hu,v,hv,hu',hv',(he _ hu _ hv hu' hv').1 h₃⟩
  rintro ⟨a,ha,b,hb,h₁,h₂,h₃⟩
  exact ⟨_,hd.1 ha,_,hd.1 hb,(hn _ ha).2 h₁,(hn _ hb).2 h₂,(he _ ha _ hb h₁ h₂).2 h₃⟩

theorem near (hi : ¬badInfinity f) (hf : SimpleZeros f) (hm : vel f m = 0) (hc : CW f m) :
    ∀ᶠ w : Coeff × Plane in 𝓝 (f,m),
      vel w.1 w.2 = 0 → (detects split w.1 w.2 ↔ detects split f m) := by
  apply persists hi hf hm
  intro a ha b hb h₁ h₂
  by_cases he : split (f,m,a,b)
  · exact (open_split he).mono fun _ hh => iff_of_true hh he
  exact (closed_split hi hm hc ha hb h₁ h₂ he).mono fun _ hh => iff_of_false hh he

theorem constant : IsLocallyConstant (fun y : sourceFields σ Q => detects split y 0) := by
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro y
  have hu := y.2.1
  have ht := near (fun h => no_event hu (.inr (.inl h))) (simple_of_mem hu)
    y.2.2.2.1.1 y.2.2.2.2.1
  have hc : Continuous (fun z : sourceFields σ Q => (z.val,(0:Plane))) :=
    continuous_subtype_val.prodMk continuous_const
  filter_upwards [(hc.tendsto y).eventually ht] with z hz
  exact propext (hz z.2.2.2.1.1)

theorem invariant {x y : sourceFields σ Q} (h : ConnectedComponents.mk x = ConnectedComponents.mk y) :
    detects split x 0 ↔ detects split y 0 := by
  apply Iff.of_eq
  exact constant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    (ConnectedComponents.coe_eq_coe'.mp h) mem_connectedComponent

end Chambers.Sector
