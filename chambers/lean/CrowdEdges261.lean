import CrowdMarks261
import RawLineClean261

open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Offset (Raw)
variable {p : Raw} {m s : Plane}

theorem Model.cp (h : Model p) : p.C<0 :=
  neg_of_mul_neg_right (lt_of_add_lt_of_nonneg_right h.gap (sq_nonneg _)) (by linarith only [h.hi])

theorem Model.line_check (h : Model p) (hg : p.g=0) (hb : p.B≠0) (hz : vel p.make m=0) :
    Check p.make m := fun ht _=> Tests.line_clean hg h.lo.ne' h.hi.ne hb h.cp.ne hz ht

theorem Model.line_zeros (h : Model p) (hg : p.g=0) (hz : vel p.make m=0) (hm : m.2≠0)
    (ha : vel p.make s=0) (hs : s.2≠0) (hn : s≠m) {z : Plane} (he : vel p.make z=0) :
    z.2=0 ∨ z=m ∨ z=s := by
  by_cases hb : z.2=0
  · exact .inl hb
  have eq (v : Plane) (hv : vel p.make v=0) (hh : v.2≠0) : v.1=0 ∧ p.C*v.2^2+p.e*v.2+p.j=0 := by
    have h₁ : v.1=0 := (mul_eq_zero.mp (by simpa [Raw.make,hg] using (rectangular p).xy hv)).resolve_right hh
    have h₂ := congrArg Prod.fst hv
    simp [vel,hom,Raw.make,h₁] at h₂
    exact ⟨h₁,by linarith only [h₂]⟩
  obtain ⟨a,ha'⟩ := eq m hz hm
  obtain ⟨b,hb'⟩ := eq s ha hs
  obtain ⟨c,hc'⟩ := eq z he hb
  by_contra! hf
  have h₁ : m.2≠s.2 := fun hh=>hn (Prod.ext (b.trans a.symm) hh.symm)
  have h₂ : m.2≠z.2 := fun hh=>hf.2.1 (Prod.ext (c.trans a.symm) hh.symm)
  have h₃ : s.2≠z.2 := fun hh=>hf.2.2 (Prod.ext (c.trans b.symm) hh.symm)
  exact h.cp.ne (poly_three ha' hb' hc' h₁ h₂ h₃).1

theorem line_nonfocus (hz : m.2=0) : 4*det p.make m≤(tr p.make m)^2 := by
  simp [Raw.make,tr,det,hz]
  nlinarith only [sq_nonneg (p.d+2*p.q*m.1-m.1)]

theorem Model.line_clear (h : Model p) (hg : p.g=0) (ha : Tests.At p.make m) (hy : 0<m.2)
    (hz : vel p.make s=0) (hd : det p.make s<0) (hu : 0<s.2) : Clear p.make m := by
  have hm : s≠m := fun he=>ha.det.not_gt (he ▸ hd)
  intro z he hv hf
  rcases h.line_zeros hg ha.zero hy.ne' hz hu.ne' hm hv with hab|hab|rfl
  · exact (hf.not_ge (line_nonfocus hab)).elim
  · exact (he hab).elim
  linarith only [hd,hf,sq_nonneg (tr p.make z)]
end Chambers.Fence.Crowd
