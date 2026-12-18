import ChartRigid261
import Config261

/-! Rank in the distinguished abscissa. For the mixed four-mark
profiles, if all the marks point against their abscissa then the
two branches of the transverse hyperbola cannot coalesce. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Chart
open Chambers.Affine
variable {f g : Coeff} {p q r : Plane}

def marks (f : Coeff) := {p ∈ zeros f | 0 < det f p}

theorem mark_count (hf : f ∈ U) :
    (marks f).ncard = (Zeros.sources f).ncard + (Zeros.sinks f).ncard := by
  have he : marks f = Zeros.sources f ∪ Zeros.sinks f := by
    ext p
    constructor
    · rintro ⟨hp,hd⟩
      rcases lt_or_gt_of_ne (trace_ne_zero hf _ hp hd) with ht|ht
      · exact .inr ⟨hp,hd,ht⟩
      exact .inl ⟨hp,hd,ht⟩
    rintro (h|h) <;> exact ⟨h.1,h.2.1⟩
  have hh := Zeros.finite (regular_of_mem hf) (simple_of_mem hf)
  rw [he]
  exact ncard_union_eq (disjoint_left.mpr fun p hp hq => hp.2.2.not_gt hq.2.2)
    (hh.subset fun _ h => h.1) (hh.subset fun _ h => h.1)

theorem Rect.xy (h : Rect f) (hp : p ∈ zeros f) : p.1*p.2 = -f 6 := by
  have he := congrArg Prod.snd hp
  rw [h.transverse] at he; change _ = (0:ℝ) at he; linarith only [he]

theorem axial_pair (hp : p ∈ zeros f) (hq : q ∈ zeros f)
    (ha : p.1 = 0) (hb : q.1 = 0) (hn : p ≠ q) : f 5*(p.2+q.2)+f 2 = 0 := by
  have hh : p.2 ≠ q.2 := fun h => hn (Prod.ext (ha.trans hb.symm) h)
  have he := congrArg Prod.fst hp
  have hu := congrArg Prod.fst hq
  simp [vel,hom,ha,hb] at he hu
  apply mul_left_cancel₀ (sub_ne_zero.mpr hh)
  linear_combination he - hu

theorem low_distinct (h : Rect f) (hc : 0 < f 5)
    (hp : p ∈ marks f) (hq : q ∈ marks f) (hn : p ≠ q) : p.1 ≠ q.1 := by
  intro he
  have hv := h.xy hp.1
  have hw := h.xy hq.1
  have ha : p.1 = 0 := by
    by_contra hh
    apply hn; apply Prod.ext he
    apply mul_left_cancel₀ hh
    rw [hv,he,hw]
  have hb : q.1 = 0 := he.symm.trans ha
  have hd := axial_pair hp.1 hq.1 ha hb hn
  have ht : det f p + det f q = -f 5*(p.2-q.2)^2 := by
    obtain ⟨h1,h2,h3,h4,h5⟩ := h
    simp [det,h1,h2,h3,h4,h5,ha,hb]
    linear_combination -(p.2+q.2)*hd
  linarith only [ht,hp.2,hq.2,mul_nonneg hc.le (sq_nonneg (p.2-q.2))]

theorem not_all_axial (h : Form f) (hm : 2 ≤ (marks f).ncard)
    (hh : f 5 < 0 → 3 ≤ (marks f).ncard) : ∃ p ∈ marks f, p.1 ≠ 0 := by
  by_contra! hn
  have hne : (marks f).Nontrivial := by
    by_contra hs
    have hu : (marks f).Subsingleton := not_nontrivial_iff.mp hs
    have hn : (marks f).Nonempty := by
      by_contra he
      simp [not_nonempty_iff_eq_empty.mp he] at hm
    obtain ⟨p,hp⟩ := hn
    have hl := ncard_le_ncard (show marks f ⊆ {p} from fun q hq => hu hq hp)
    rw [ncard_singleton] at hl
    omega
  obtain ⟨p,hp,q,hq,hd⟩ := hne
  rcases h.2 with hc|hc
  · exact low_distinct h.1 hc.2.2 hp hq hd ((hn p hp).trans (hn q hq).symm)
  have he := axial_pair hp.1 hq.1 (hn p hp) (hn q hq) hd
  have hs : marks f ⊆ {p,q} := by
    intro r hr
    rcases eq_or_ne r p with rfl|hneq
    · simp
    have ht := axial_pair hp.1 hr.1 (hn p hp) (hn r hr) hneq.symm
    have hi : r.2 = q.2 := by
      apply mul_left_cancel₀ hc.2.ne
      linarith only [ht,he]
    rw [Prod.ext ((hn r hr).trans (hn q hq).symm) hi]; simp
  have ht := ncard_le_ncard hs
  rw [ncard_pair hd] at ht
  have hn' := hh hc.2
  omega

theorem Rect.on_axis (h : Rect f) (ha : f 6 = 0)
    (hp : p ∈ marks f) (hx : p.1 ≠ 0) : 0 < p.1 * tr f p := by
  have he := h.xy hp.1
  rw [ha,neg_zero,mul_eq_zero] at he
  have hy := he.resolve_left hx
  have hd : p.1 * tr f p = p.1^2 + det f p := by
    obtain ⟨h1,h2,h3,h4,h5⟩ := h
    simp [det,tr,h1,h2,h3,h4,h5,hy]; ring
  rw [hd]; exact add_pos_of_nonneg_of_pos (sq_nonneg _) hp.2

end Chambers.Chart
