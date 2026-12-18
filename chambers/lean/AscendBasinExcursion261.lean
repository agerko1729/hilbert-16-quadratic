import AscendBasinOpp261

/-! An increasing excursion across a tilted line would have
to leave on the side where the field points farther in. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles
variable {X y : ℝ → ℝ} {s t u T a b : ℝ}

theorem cant_cross (hX : Differentiable ℝ X) (hy : Differentiable ℝ y)
    (hb : b<0) (hp : ∀ t, 0<y t)
    (hf : ∀ t, 0≤X t → 0<deriv y t)
    (hg : ∀ t, X t=0 → ∃ c>0, deriv X t=c*(a*y t+b))
    (hs : X s≤0) (hu : X u≤0) (hl : s<t) (hr : t<u) : X t≤0 := by
  by_contra! ht
  let C := {x | X x≤0}
  have hc : IsClosed C := isClosed_le hX.continuous continuous_const
  obtain ⟨l,⟨hsl,h₀⟩,hmax⟩ := (isCompact_Icc.inter_right hc).exists_isMaxOn
    (show (Icc s t ∩ C).Nonempty from ⟨s,⟨le_rfl,hl.le⟩,hs⟩) continuousOn_id
  obtain ⟨r,⟨hru,h₁⟩,hmin⟩ := (isCompact_Icc.inter_right hc).exists_isMinOn
    (show (Icc t u ∩ C).Nonempty from ⟨u,⟨hr.le,le_rfl⟩,hu⟩) continuousOn_id
  have hlt : l<t := hsl.2.lt_of_ne (fun e => ht.not_ge (e ▸ h₀))
  have htr : t<r := hru.1.lt_of_ne (fun e => ht.not_ge (e.symm ▸ h₁))
  have hin (x : ℝ) (hx : x∈Ioo l r) : 0<X x := by
    by_contra! hn
    rcases le_total x t with he|he
    · exact hx.1.not_ge (hmax ⟨⟨hsl.1.trans hx.1.le,he⟩,hn⟩)
    exact hx.2.not_ge (hmin ⟨⟨he,hx.2.le.trans hru.2⟩,hn⟩)
  obtain ⟨l',hl',he,hd⟩ := Confinement.ascending_zero hlt (fun x _ => hX x) h₀ ht.le
  obtain ⟨r',hr',hj,hk⟩ := Confinement.descending_zero htr (fun x _ => hX x) ht.le h₁
  have he₁ : l'=l := le_antisymm (le_of_not_gt fun h => (hin _ ⟨h,hl'.2.trans_lt htr⟩).ne' he) hl'.1
  have he₂ : r'=r := hr'.2.antisymm (le_of_not_gt fun h => (hin _ ⟨hlt.trans_le hr'.1,h⟩).ne' hj)
  subst l';subst r'
  have hm : StrictMonoOn y (Icc l r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hy.continuous.continuousOn
    rw [interior_Icc]
    exact fun x hx => hf x (hin x hx).le
  have hy' := hm (left_mem_Icc.mpr (hlt.trans htr).le) (right_mem_Icc.mpr (hlt.trans htr).le) (hlt.trans htr)
  obtain ⟨d,hd₀,hd₁⟩ := hg l he
  obtain ⟨k,hk₀,hk₁⟩ := hg r hj
  have hd₂ := nonneg_of_mul_nonneg_right (hd₁ ▸ hd) hd₀
  have hk₂ := nonpos_of_mul_nonpos_right (hk₁ ▸ hk) hk₀
  have ha := pos_of_mul_pos_left (show 0<a*y l by linarith only [hd₂,hb]) (hp l).le
  linarith only [hd₂,hk₂,mul_lt_mul_of_pos_left hy' ha]

theorem tip_bound (hX : Differentiable ℝ X) (hy : Differentiable ℝ y)
    (hT : 0<T) (hy' : Function.Periodic y T) (hb : b<0) (hp : ∀ t, 0<y t)
    (hf : ∀ t, 0≤X t → 0<deriv y t)
    (hg : ∀ t, X t=0 → ∃ c>0, deriv X t=c*(a*y t+b)) (t : ℝ) : X t≤0 := by
  have H (s : ℝ) : ∃ w∈Ioo s (s+T), X w≤0 := by
    by_contra! hn
    have hm : StrictMonoOn y (Icc s (s+T)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hy.continuous.continuousOn
      rw [interior_Icc]
      exact fun x hx => hf x (hn x hx).le
    have hu : s<s+T := by linarith
    exact (hm (left_mem_Icc.mpr hu.le) (right_mem_Icc.mpr hu.le) hu).ne (hy' s).symm
  obtain ⟨l,hl,h₀⟩ := H (t-T)
  obtain ⟨r,hr,h₁⟩ := H t
  exact cant_cross hX hy hb hp hf hg h₀ h₁ (by linarith only [hl.2]) hr.1

end Chambers.Ascend.Basin
