import OffsetRaw261
import TieDuration261
open Set
noncomputable section
namespace Chambers.Tie
open Chambers.Affine
open FourCycles (DoubleParams)
variable {p : DoubleParams} {m : Plane}

def wide (f : Coeff) (m : Plane) := 1 < (sizes f m).2

theorem wide.occ {f : Coeff} (h : wide f m) : occupied f m :=
  occupied_iff.mpr (ne_of_gt (zero_lt_one.trans h))

theorem Shape.thin (h : Shape p) (hf : Offset.form p ∈ U) (hm : 0 < m.2) :
    ¬wide (Offset.form p) m := by
  intro hg
  have he := (occupied_focus hg.occ).1
  have ht := occupied_trace hf hg.occ
  rw [←field_trace,Offset.form_field] at ht
  rw [←field_eval,Offset.form_field] at he
  have hn := h.toShape.trace_ne he ht
  have ha : (p.field.nest m).Subsingleton := by
    apply h.toShape.nest hm (sub_ne_zero.mpr hn)
    intro g
    rcases lt_or_gt_of_ne hn with hm'|hm'
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr hm') (h.attracts g hm')
    exact mul_pos (sub_pos.mpr hm') (h.repels g hm')
  change 1 < ((field (Offset.form p)).nest m).encard at hg
  rw [Offset.form_field] at hg
  exact hg.not_ge (Set.encard_le_one_iff_subsingleton.mpr ha)

theorem raw (w : Offset.Raw) (hn : 0 < w.N) (hu : w.make ∈ U) (hw : m.2 ≠ 0)
    (h : ∀ s : ℝ, s ≠ 0 → Shape (w.target s)) : ¬wide w.make m := by
  intro hg
  obtain ⟨s,hs,hd,hm⟩ := w.choice hn hw
  have hx := w.transfer s hn hs hd
  have he := hx.regular.mpr ((scale_U hs _).mpr hu)
  apply (h s hs).thin he hm
  unfold wide at hg ⊢
  rwa [sizes_scale hs,hx.sizes_eq,add_zero] at hg

end Chambers.Tie
