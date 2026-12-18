import PivotParallel261
import PivotRay261
import EquatorNode261

/-! In the three-direction case a recurrent network always has a
unique uncut positive-index zero. It is a focus. -/
open Set Filter
noncomputable section
namespace Chambers.Network
open Chambers.Affine Chambers.Sense
variable {f : Coeff} {N : Network f} {p q v : Plane}

theorem saddle_bound (hi : LeadingRegular f) (hs : SimpleZeros f)
    (hp : vel f p = 0) (hq : vel f q = 0) (hn : q ≠ p)
    (h₁ : 0 < det f p) (h₂ : 0 < det f q) :
    (Zeros.saddles f).ncard ≤ 2 := by
  let S := Zeros.saddles f
  have hf := Zeros.finite hi hs
  have hs' : S ⊆ zeros f := fun _ h => h.1
  have hpf : p ∉ S := fun h => h₁.not_gt h.2
  have hqf : q ∉ insert p S := by rintro (he|he); exact hn he; exact h₂.not_gt he.2
  have ha : insert q (insert p S) ⊆ zeros f := insert_subset hq (insert_subset hp hs')
  have ht := (ncard_le_ncard ha hf).trans (Zeros.index_sum hi hs).1
  rw [ncard_insert_of_notMem hqf ((hf.subset hs').insert p),
    ncard_insert_of_notMem hpf (hf.subset hs')] at ht
  change S.ncard ≤ 2
  omega

private theorem parallel_pair {S : Set Plane} (hs : S.Finite) (hn : S.ncard ≤ 2)
    {r s u v : Plane} (hr : r ∈ S) (ht : s ∈ S) (hre : r ≠ s)
    (hu : u ∈ S) (hv : v ∈ S) (hue : u ≠ v) :
    (r = u ∧ s = v) ∨ (r = v ∧ s = u) := by
  have h : {r,s} ⊆ S := insert_subset hr (singleton_subset_iff.mpr ht)
  have he : {r,s} = S := eq_of_subset_of_ncard_le h (by rwa [ncard_pair hre]) hs
  rw [←he] at hu hv
  simp only [mem_insert_iff,mem_singleton_iff] at hu hv
  aesop

theorem three_unique (hi : ¬badInfinity f) (hs : SimpleZeros f) (ht : angularTag f = 3)
    (hp : vel f p = 0) (hq : vel f q = 0) (h₁ : 0 < det f p) (h₂ : 0 < det f q)
    (hc : N.Uncut p) (hd : N.Uncut q) : q = p := by
  by_contra! hn
  have hr := N.uncut_focus hi hs hp h₁ hc
  have hs' := N.uncut_focus hi hs hq h₂ hd
  have hl := ((infinity_regular_iff f).mp hi).1
  have hf : (Zeros.saddles f).Finite := (Zeros.finite hl hs).subset (fun _ h => h.1)
  have H (v : Plane) (hv : v ≠ 0) (ha : ang f v = 0) (hw : N.Away v) :=
    (double_cut hp hq hn hr hs' hc hd hv ha hw).2
  by_cases hn' : leadingTag f = 2
  · obtain ⟨u,hu,hh,hw⟩ := Equator.has_node hi ht
    obtain ⟨r,h₁,s,h₂,hrs,_⟩ := H u hu hh (N.away_node hu hh hw)
    exact hrs (Axes.sparse hl hs hn' h₁ h₂)
  have ha (v : Plane) : N.Away v := fun q hq hw => ((N.interior hi hn' q hq).ne' hw).elim
  obtain ⟨u,v,hu,hv,hw⟩ := Equator.two hi ht
  obtain ⟨r,h₁',s,h₂',hrs,he⟩ := H u (Axes.wedge_ne_left hu) hv (ha u)
  obtain ⟨a,h₃,b,h₄,hab,he'⟩ := H v (Axes.wedge_ne_right hu) hw (ha v)
  have hj := (Axes.different hu (sub_ne_zero.mpr hrs)).resolve_left fun h => h he
  rcases parallel_pair hf (saddle_bound hl hs hp hq hn h₁ h₂) h₁' h₂' hrs h₃ h₄ hab with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hj he'
  apply hj
  simp only [wedge,Prod.fst_sub,Prod.snd_sub] at *
  linarith only [he']

theorem pivot_of_unique (N : Network f) (hi : ¬badInfinity f) (hs : SimpleZeros f)
    (hu : ∀ p q, vel f p = 0 → vel f q = 0 → 0 < det f p → 0 < det f q →
      N.Uncut p → N.Uncut q → q = p) : ∃ p, N.Pivot p := by
  obtain ⟨p,hp,hd,he⟩ := N.uncut_mark hi hs
  refine ⟨p,hp,N.uncut_focus hi hs hp hd he,he,?_⟩
  intro q hq hd' hn
  by_contra! hc
  exact hn (hu p q hp hq hd (lt_of_le_of_ne hd' (hs q hq).symm) he hc)

theorem pivot_of_three (N : Network f) (hi : ¬badInfinity f) (hs : SimpleZeros f)
    (ht : angularTag f = 3) : ∃ p, N.Pivot p :=
  N.pivot_of_unique hi hs (fun _ _ => three_unique hi hs ht)

theorem pivot_nonparallel (N : Network f) (hi : ¬badInfinity f) (hs : SimpleZeros f)
    {v : Plane} (hv : v ≠ 0) (ha : ang f v = 0) (ht : N.Away v)
    (hw : ¬∃ a, ∀ t : ℝ, wedge v (vel f (a+t • v)) = 0) : ∃ p, N.Pivot p := by
  apply N.pivot_of_unique hi hs
  intro p q hp hq h₁ h₂ hc hd
  by_contra! hn
  exact hw (double_cut hp hq hn (N.uncut_focus hi hs hp h₁ hc) (N.uncut_focus hi hs hq h₂ hd)
    hc hd hv ha ht).1

end Chambers.Network