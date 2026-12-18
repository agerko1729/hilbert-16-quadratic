import DiskStep261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Solution

variable {f : Coeff} {x y : ℝ → Space} {a b c d u : ℝ}

theorem partialDisk.agree (hx : partialDisk f x (Ioo a b)) (hy : partialDisk f y (Ioo c d))
    (h₁ : u ∈ Ioo a b) (h₂ : u ∈ Ioo c d) (he : x u = y u) :
    EqOn x y (Ioo a b ∩ Ioo c d) := by
  have hf : ContDiff ℝ 1 (compact f) := by unfold compact radial hom; fun_prop
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    disk_compact hf.locallyLipschitz.locallyLipschitzOn
  have hm : u ∈ Ioo a b ∩ Ioo c d := ⟨h₁,h₂⟩
  rw [Ioo_inter_Ioo] at hm ⊢
  refine ODE_solution_unique_of_mem_Ioo (v:=fun _ => compact f) (s:=fun _ => disk)
    (fun _ _ => hK) hm (fun t ht => hx t ?_) (fun t ht => hy t ?_) he
  · rw [←Ioo_inter_Ioo] at ht; exact ht.1
  · rw [←Ioo_inter_Ioo] at ht; exact ht.2

private theorem copy {z : ℝ → Space} (h : partialDisk f x (Ioo a b)) (he : EqOn z x (Ioo a b)) :
    partialDisk f z (Ioo a b) := by
  intro t ht
  have hz : z =ᶠ[𝓝 t] x := Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) (fun _ hu => he hu)
  rw [he ht]
  exact ⟨(h t ht).1.congr_of_eventuallyEq hz,(h t ht).2⟩

private theorem glue (hx : partialDisk f x (Ioo a b)) (hy : partialDisk f y (Ioo c d))
    (h₁ : u ∈ Ioo a b) (h₂ : u ∈ Ioo c d) (he : x u = y u) :
    ∃ z, EqOn z x (Ioo a b) ∧ EqOn z y (Ioo c d) ∧ partialDisk f z (Ioo a d) := by
  let z := fun t => if t ∈ Ioo a b then x t else y t
  have h₃ : EqOn z x (Ioo a b) := fun _ ht => ite_eq_left ht
  have h₄ : EqOn z y (Ioo c d) := by
    intro t ht; unfold z
    split
    · rename_i hv
      exact hx.agree hy h₁ h₂ he ⟨hv,ht⟩
    · rfl
  refine ⟨z,h₃,h₄,?_⟩
  intro t ht
  rcases le_total t u with h|h
  · exact copy hx h₃ _ ⟨ht.1,h.trans_lt h₁.2⟩
  · exact copy hy h₄ _ ⟨h₂.1.trans_le h,ht.2⟩

theorem partialDisk.shift (hx : partialDisk f x (Ioo a b)) (u : ℝ) :
    partialDisk f (fun t => x (t-u)) (Ioo (u+a) (u+b)) := by
  intro t ht
  obtain ⟨h₀,h₁⟩ := hx (t-u) ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have h' := h₀.scomp t ((hasDerivAt_id' t).sub_const u)
  rw [one_smul] at h'
  exact ⟨h',h₁⟩

private theorem extend {ε r : ℝ} (hε : 0 < ε) (hr : ε ≤ r)
    (h : ∀ p ∈ disk, ∃ x, x 0 = p ∧ partialDisk f x (Ioo (-ε) ε))
    (hx : partialDisk f x (Ioo (-r) r)) :
    ∃ z, z 0 = x 0 ∧ partialDisk f z (Ioo (-(r+ε/2)) (r+ε/2)) := by
  let t := r-ε/2
  have ht : t ∈ Ioo (-r) r := by unfold t; constructor <;> linarith
  have ht' : -t ∈ Ioo (-r) r := ⟨neg_lt_neg ht.2,by linarith [ht.1]⟩
  have hzero : 0 ∈ Ioo (-r) r := by constructor <;> linarith
  have hs (u : ℝ) : u ∈ Ioo (u+ -ε) (u+ε) := by constructor <;> linarith
  have he₁ : t+ε = r+ε/2 := by unfold t; ring
  have he₂ : -t+ -ε = -(r+ε/2) := by unfold t; ring
  obtain ⟨y,hy,hy'⟩ := h _ (hx t ht).2
  obtain ⟨w,hw,hw'⟩ := h _ (hx (-t) ht').2
  obtain ⟨v,hv,_,hv'⟩ := glue hx (hy'.shift t) ht (hs t) (by simp [hy])
  have he : -t ∈ Ioo (-r) (t+ε) := ⟨ht'.1,by rw [he₁]; linarith [ht'.2]⟩
  obtain ⟨z,_,hz,hz'⟩ := glue (hw'.shift (-t)) hv' (hs (-t)) he (by simp [hw,hv ht'])
  refine ⟨z,(hz (show 0 ∈ Ioo (-r) (t+ε) from ⟨hzero.1,by rw [he₁]; linarith⟩)).trans
    (hv hzero),?_⟩
  rwa [he₁,he₂] at hz'

theorem complete (f : Coeff) {p : Space} (hp : p ∈ disk) :
    ∃ x, x 0 = p ∧ Solution f x := by
  obtain ⟨ε,hε,h⟩ := uniform_step f
  let r := fun n : ℕ => ε+ n*(ε/2)
  have hr (n) : ε ≤ r n := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (half_pos hε).le)
  have hz (n) : (0:ℝ) ∈ Ioo (-(r n)) (r n) := ⟨neg_neg_of_pos (hε.trans_le (hr n)),hε.trans_le (hr n)⟩
  have ha (n : ℕ) : ∃ x, x 0 = p ∧ partialDisk f x (Ioo (-(r n)) (r n)) := by
    induction n with
    | zero => simpa [r] using h p hp
    | succ n ih =>
      obtain ⟨x,h₀,hx⟩ := ih
      obtain ⟨z,h₁,hz'⟩ := extend hε (hr n) h hx
      rw [show r (n+1) = r n + ε/2 by simp [r]; ring]
      exact ⟨z,h₁.trans h₀,hz'⟩
  have hr' (t : ℝ) : ∃ n : ℕ, t ∈ Ioo (-(r n)) (r n) := by
    obtain ⟨n,hn⟩ := exists_nat_gt (|t|/(ε/2))
    exact ⟨n,abs_lt.mp (((div_lt_iff₀ (half_pos hε)).mp hn).trans (lt_add_of_pos_left _ hε))⟩
  choose x h₀ hx using ha
  choose n hn using hr'
  let z := fun t => x (n t) t
  have he (i : ℕ) : EqOn z (x i) (Ioo (-(r i)) (r i)) := by
    intro t ht
    exact (hx (n t)).agree (hx i) (hz _) (hz _) ((h₀ _).trans (h₀ i).symm) ⟨hn t,ht⟩
  have h' (t) := copy (hx (n t)) (he (n t)) t (hn t)
  exact ⟨z,h₀ _,fun t => (h' t).2,fun t => (h' t).1⟩

end Chambers.Solution
