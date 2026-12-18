import ChartLabel261

/-! A distinction between three groups of mixed fields with four
finite equilibria. The mark orientation is the ordinary trace sign. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Chart
open Chambers.Affine
variable {f g : Coeff} {s : ℝ} {p q : Plane}

def Mixed (w : Profile) := w = (3,2,1,1) ∨ w = (3,1,1,2) ∨ w = (3,1,2,1)
def Back (f : Coeff) := ∀ p ∈ marks f, p.1 * tr f p < 0
open Classical in
def mixed (f : Coeff) : ℕ := if Back f then if 0 < f 6 then 1 else 2 else 0

theorem Mixed.count (hf : f ∈ U) (h : Mixed (profile f)) :
    angularTag f = 3 ∧ leadingTag f ≠ -2 ∧ 2 ≤ (marks f).ncard ∧
    (leadingTag f = 2 → 3 ≤ (marks f).ncard) := by
  have he := (Zeros.profile_index hf).2
  rw [mark_count hf]
  simp only [profile,Zeros.counts,Mixed,Prod.mk.injEq] at h
  omega

theorem alt (hf : f ∈ U) (hp : Mixed (profile f)) (h : Form f) :
    (f 6 ≠ 0 ∧ Back f) ∨ ∃ p ∈ marks f, 0 < p.1*tr f p := by
  by_cases hh : f 6 = 0
  · have ha := hp.count hf
    have ht : f 5 < 0 → 3 ≤ (marks f).ncard := by
      intro hh; apply ha.2.2.2
      rcases h.tags with h|h
      · exact (hh.not_gt h.2.2.1).elim
      exact h.2.2
    obtain ⟨p,hp,hz⟩ := not_all_axial h ha.2.2.1 ht
    exact .inr ⟨p,hp,h.1.on_axis hh hp hz⟩
  by_cases hb : Back f
  · exact .inl ⟨hh,hb⟩
  unfold Back at hb
  push Not at hb
  obtain ⟨p,hp,hz⟩ := hb
  have hv := h.1.xy hp.1
  have hx : p.1 ≠ 0 := left_ne_zero_of_mul (hv.trans_ne (neg_ne_zero.mpr hh))
  exact .inr ⟨p,hp,hz.lt_of_ne' (mul_ne_zero hx (trace_ne_zero hf p hp.1 hp.2))⟩

theorem product_rate {b : Coeff → Plane} (h : Zeros.Branch f p b) :
    Tendsto (fun g => (b g).1 * tr g (b g)) (𝓝 f) (𝓝 (p.1*tr f p)) := by
  have hc : ContinuousAt (fun g => (b g).1 * tr g (b g)) f :=
    h.continuous.fst.mul (Zeros.tr_continuous.continuousAt.comp (continuousAt_id.prodMk h.continuous))
  simpa only [h.start] using hc.tendsto

theorem stable_sign {X : Type*} [TopologicalSpace X] {a : X} {x : ℝ} {t : X → ℝ}
    (h : Tendsto t (𝓝 a) (𝓝 x)) (hx : x ≠ 0) : ∀ᶠ b in 𝓝 a, (0 < t b ↔ 0 < x) := by
  rcases lt_or_gt_of_ne hx with hx|hx
  · exact (h.eventually (gt_mem_nhds hx)).mono (fun _ ht => iff_of_false ht.not_gt hx.not_gt)
  exact (h.eventually (lt_mem_nhds hx)).mono (fun _ ht => iff_of_true ht hx)

theorem mixed_local (hf : f ∈ U) (hm : Mixed (profile f)) (h : Form f) :
    ∀ᶠ g in 𝓝 f, mixed g = mixed f := by
  classical
  obtain ⟨b,hb,hbij⟩ := mark_branches hf
  rcases alt hf hm h with ⟨hn,he⟩|⟨p,hp,ht⟩
  · have hs := stable_sign ((continuous_apply (6:Fin 12)).tendsto f) hn
    have hh : ∀ᶠ g in 𝓝 f, ∀ p ∈ marks f, (b p g).1*tr g (b p g) < 0 := by
      have hf' := Zeros.finite (regular_of_mem hf) (simple_of_mem hf)
      apply (hf'.subset (show marks f ⊆ zeros f from fun _ h => h.1)).eventually_all.mpr
      intro p hp
      exact (product_rate (hb p hp)).eventually (gt_mem_nhds (he p hp))
    filter_upwards [hs,hh,hbij] with g hs hh hg
    have hv : Back g := by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := hg.2.2 hp
      exact hh _ hq
    simp only [mixed,ite_eq_left he,ite_eq_left hv,hs]
  have hn : ¬ Back f := fun he => ht.not_gt (he p hp)
  filter_upwards [hbij,(product_rate (hb p hp)).eventually (lt_mem_nhds ht)] with g hg hh
  have hv : ¬ Back g := fun he => hh.not_gt (he _ (hg.1 hp))
  simp only [mixed,ite_eq_right hv,ite_eq_right hn]

theorem mixed_scale (hs : 0 < s) (h : Pushes (scale s) 0 f g) (he : g 6 = s*f 6) :
    mixed g = mixed f := by
  classical
  have hb : Back g ↔ Back f := by
    constructor
    · intro hg p hp
      rw [←product_push h p]
      exact hg _ ((scale_marks h p).2 hp)
    intro hf p hp
    have he := act_inv (scale s) p h.nonsingular
    rw [←he,scale_marks h] at hp
    rw [←he,product_push h]
    exact hf _ hp
  simp only [mixed,hb,he,mul_pos_iff_of_pos_left hs]

theorem mixed_label : Label Mixed mixed :=
  ⟨fun _ hf hp => ⟨(hp.count hf).1,(hp.count hf).2.1⟩,fun _ => mixed_local,
    fun _ _ _ => mixed_scale⟩

end Chambers.Chart
