import CrowdChart261

/-! No asymmetric double nests with four stations and one
direction at infinity in positive degree. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Offset (Raw)
variable {p : Raw} {m n : Plane} {f : Coeff}

theorem Both.counts (h : Both p m n) :
    (sizes p.make m).1 = (sizes p.make m).2+(sizes p.make n).2 := by
  let F := field p.make
  have he : F.cycles=F.nest m ∪ F.nest n := by
    ext G
    constructor
    · intro hG
      rcases h.around hG.1 with hh|hh
      · exact .inl ⟨hG,(field_eval _ _).trans h.top.zero,hh⟩
      exact .inr ⟨hG,(field_eval _ _).trans h.bot.zero,hh⟩
    rintro (hp|hp) <;> exact hp.1
  have hd : Disjoint (F.nest m) (F.nest n) := by
    rw [disjoint_left];intro G hG hG'
    have hp := (side hG.1.1 hG.2.2).resolve_right (fun hh => h.hiY.not_gt hh.1)
    have hn := (side hG.1.1 hG'.2.2).resolve_left (fun hh => h.loY.not_gt hh.1)
    obtain ⟨z,hz,_,_,e⟩ := hG.1.1
    have hs : z 0∈G := e ▸ mem_range_self 0
    exact (hp.2 _ hs).not_gt (hn.2 _ hs)
  change F.cycles.encard=_
  rw [he,encard_union_eq hd];rfl


theorem one {t : ℝ} (h : Tests.At f m) (ht : tr f m≠0) (hv : Tests.Signed (field f) m t) :
    (sizes f m).2=1 := by
  obtain ⟨G,hG,hs⟩ := h.showUp.resolve_left (fun he => ht ((field_trace _ _).symm.trans he))
  have hh := (hv.member ((field_eval _ _).trans h.zero) hG hs).1
  exact le_antisymm (encard_le_one_iff_subsingleton.mpr hv.1) (one_le_encard_iff_nonempty.mpr ⟨G,hh⟩)
theorem Both.exact (h : Both p m n) (hv : p.make∈U) : sizes p.make m=(2,1) := by
  have ht := trace_ne_zero hv m h.top.zero h.top.det
  have hb := trace_ne_zero hv n h.bot.zero h.bot.det
  have hm := one h.top ht (h.high ht)
  have hn := one h.bot hb (h.low hb)
  exact Prod.ext (by rw [h.counts,hm,hn];norm_num) hm
theorem exact {x : Dual.Fields 1} (hl : leadingTag x=2) (hv : (Zeros.saddles x).ncard≠0) :
    sizes x.val 0=(2,1) := by
  obtain ⟨p,m,n,h⟩ := charted hl hv
  exact h.size.symm.trans (h.both.exact h.regular)
end Chambers.Fence.Crowd