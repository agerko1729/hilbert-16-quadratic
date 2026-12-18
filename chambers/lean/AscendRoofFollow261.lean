import AscendRoofWall261
import AscendRoofCone261

/-! Saturated triples in the outward cone stay on the
side without a second nest. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles (Params)
open Bautin (model)
open Bautin.Sky (Flight Roof slope)
variable {p : Params} {T : ℝ} {f : ℝ → Base}

theorem outward_safe (hU : model (fit p (f 0))∈U) (h₀ : (fit p (f 0)).field.cycles.encard=3)
    (hf : ∀ t∈Icc 0 T,LargerSide (fit p (f t)) ∧ Full p (f t) ∧
      ∃ d, HasDerivAt f d t ∧ outward (fit p (f t)) d) :
    ∀ t∈Icc 0 T, model (fit p (f t))∈U := by
  let F := fun t => model (fit p (f t))
  have hc : ContinuousOn F (Icc 0 T) := by
    intro t ht
    obtain ⟨d,hd,_⟩ := (hf t ht).2.2
    exact ((fit_cont p).continuousAt.comp hd.continuousAt).continuousWithinAt
  intro t ht
  by_contra hn
  let S := Icc 0 T ∩ F ⁻¹' Uᶜ
  have hS : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_Icc open_U.isClosed_compl
  obtain ⟨x,⟨hx,hbad⟩,hl⟩ := (isCompact_Icc.of_isClosed_subset hS inter_subset_left).exists_isLeast ⟨t,ht,hn⟩
  change F x∉U at hbad
  have hy : 0<x := by
    rcases hx.1.eq_or_lt with e|e
    · subst x
      exact (hbad hU).elim
    exact e
  have had (t : ℝ) (ht : t∈Ico 0 x) : F t∈U := by
    by_contra he
    exact ht.2.not_ge (hl ⟨⟨ht.1,ht.2.le.trans hx.2⟩,he⟩)
  have keep (t : ℝ) (ht : t∈Ico 0 x) : (fit p (f t)).field.cycles.encard=3 := by
    have hk := hc.mono (Icc_subset_Icc_right (ht.2.le.trans hx.2))
    have hu : F '' Icc 0 t⊆U := by
      rintro _ ⟨s,hs,rfl⟩;exact had s ⟨hs.1,hs.2.trans_lt ht.2⟩
    have hv := ((convex_Icc (0:ℝ) t).isPathConnected ⟨0,le_rfl,ht.1⟩).image' hk
    have hj := (hv.joinedIn _ (mem_image_of_mem F ⟨ht.1,le_rfl⟩) _ (mem_image_of_mem F ⟨le_rfl,ht.1⟩)).mono hu
    have hg := Bautin.same_count (mk_eq_of_joined hj.joined_subtype)
    change (field (F t)).cycles.encard=(field (F 0)).cycles.encard at hg
    simp only [F,model_field,h₀] at hg
    exact hg
  obtain ⟨hp,⟨hb,m,⟨s⟩⟩,d,hd,hv⟩ := hf x hx
  have hz : circuit (model (fit p (f x))) := by
    by_contra he;exact hbad (s.full_regular hp hb he)
  obtain ⟨u⟩ := s.only_back hp hb hz
  have hu : u.firstValue≤slope u.b := by
    apply Bautin.Sky.front_absence hp u
    exact fun hn => hn.self_of_nhds ⟨hp,s.no_front_fence hp hb⟩
  have he : ∀ᶠ t in 𝓝[<] x, LargerSide (fit p (f t)) ∧ ¬Nonempty (Roof (fit p (f t)).flipped) := by
    filter_upwards [Ioo_mem_nhdsLT hy] with t ht
    obtain ⟨hp,⟨hb,m,⟨s⟩⟩,_⟩ := hf t ⟨ht.1.le,ht.2.le.trans hx.2⟩
    exact ⟨hp,s.no_back_roof hp hb (keep t ⟨ht.1.le,ht.2⟩)⟩
  obtain ⟨t,he,hh⟩ := (he.and (before_roof hd hp hv u hu)).exists
  exact he.2 (hh he.1)

end Chambers.Ascend