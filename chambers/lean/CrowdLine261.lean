import CrowdKnot261

open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Offset (Raw)
variable {p : Raw} {m s : Plane}
theorem line_only (hg : p.g=0) (ha : Tests.At p.make m) (hy : 0<m.2) (hb : p.B≠0)
    (hs : Tests.At p.make s) : s=m := by
  by_contra he
  have hu := Sense.opposite ha.zero hs.zero he (focal ha) (focal hs)
  simp [Network.sense,jac,Raw.make] at hu
  exact line_no_bottom hg ha hy hb (neg_of_mul_neg_right hu hy.le) hs
theorem line_strong (hs : SimpleZeros p.make) (hg : p.g=0) (ha : Tests.At p.make m)
    (hy : 0<m.2) (ht : tr p.make m≠0) : ¬badFinite p.make := by
  rintro ⟨z,hz,he|⟨he,hr⟩⟩
  · exact hs _ hz he
  have hu : Tests.At p.make z := ⟨hz,he,.inl ((field_trace _ _).trans hr)⟩
  exact ht (line_only hg ha hy (line_nonzero hg ha hy ht) hu ▸ hr)

theorem Model.line_clean (h : Model p) (hg : p.g=0) (ha : Tests.At p.make m)
    (hy : 0<m.2) (ht : tr p.make m≠0) : ¬neutral p.make := by
  have hb := line_nonzero hg ha hy ht
  have he := Tests.line_clean hg h.lo.ne' h.hi.ne hb h.cp.ne ha.zero ht
  apply he.no_neutral
  intro G hG
  obtain ⟨q,⟨hz,hd⟩,hh,_⟩ := FourCycles.periodic_orbit_mark hG
  rw [field_eval] at hz
  rw [field_trace,field_det] at hd
  have hu : Tests.At p.make q := ⟨hz,by linarith only [hd,sq_nonneg (tr p.make q)],.inr ⟨G,hG,hh⟩⟩
  exact line_only hg ha hy hb hu ▸ hh

theorem Model.line_usable (h : Model p) (hi : ¬badInfinity p.make) (ha : angularTag p.make=1)
    (hs : SimpleZeros p.make) (hu : Full p.make) (hg : p.g=0) (hy : s.2=0) (hd : det p.make s<0)
    (hx : ∀ z,vel p.make z=0 → det p.make z<0 → z=s) (hm : Tests.At p.make m)
    (hp : 0<m.2) (ht : tr p.make m≠0) : p.make∈U := by
  apply (regular_iff _).mpr
  rintro (he|he|he|he)
  · exact line_strong hs hg hm hp ht he
  · exact hi he
  · exact h.line_clean hg hm hp ht he
  exact line_free hi ha hs hu hg hy hd hx he
end Chambers.Fence.Crowd
