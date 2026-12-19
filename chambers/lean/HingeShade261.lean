import HingeLight261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
variable {c:ℝ}
open FourCycles Confinement One.Stable Ascend
open Tests (Ceiling)
open Rock.Marina (Sharp)
theorem Safe.hyp (hs:Safe f m) (hh:(field f).T (1,0)=0)
    (ha:2≤((field f).hyperbolicNest m).encard):f∈U:=by
  let F:=field f
  have hv:F.hyperbolicNest m⊆F.nest m:=fun _ hg=>hg.1
  have he:(F.nest m).encard=2:=le_antisymm hs.ceiling (ha.trans (encard_mono hv))
  have hm:m∈F.good:=(disk_marks _).subset_good (Corners.positive_mark (n:=2) he (by decide))
  have hu:Corners.Room f m:=⟨hs.1,(field_eval ..).symm.trans hm.1,(good_det hm).trans_eq (field_det ..)⟩
  have hr:F.hyperbolicNest m=F.nest m:=((nest_finite _ _).subset hv).eq_of_subset_of_encard_le hv (he.le.trans ha)
  have hn:¬neutral f:=by
    apply Capture.nonneutral_of_hyperbolic
    intro G hG
    have h₁:G∈F.nest m:=strong_orbit hG hm.1 hh ((field_trace ..).trans_ne hs.2.1.ne') (hu.surround hG)
    rw [←hr] at h₁
    exact h₁.2
  exact hs.reg hn he.ge
theorem Same.deform (u:Retention.Affine) (t:ℝ):Same f (Perturb.deform f u t):=by
  have hv (i:Fin 12) (hi:i=3∨i=4∨i=5∨i=9∨i=10∨i=11):Perturb.deform f u t i=f i:=by
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  intro v
  simp [hom,hv]
theorem Same.horizon (h:Same f g) (ha:ang f v=0):ang g v=0:=by
  unfold ang at *
  rw [←h];exact ha
def Shade (f:Coeff):=∃ᶠg in 𝓝 f,g∈U ∧ Same f g
theorem Patch.still (h:Patch f) (ha:ang f (1,0)=0):Shade f:=by
  obtain ⟨m,he,hs,hn⟩:=h
  obtain ⟨u,z,hz,hc,hg⟩:=Retention.one_nest_physical (n:=2) (by decide) (hn.me he)
  have ht:Tendsto z (𝓝[>] 0) (𝓝 m):=hz ▸ hc.tendsto.mono_left nhdsWithin_le_nhds
  have hk:=Perturb.deform_limit (f:=f) u
  apply hk.frequently;apply Eventually.frequently
  filter_upwards [(hk.prodMk_nhds ht).eventually hs.near,hg] with t h hh
  have ho:=Same.deform (f:=f) u t
  exact ⟨h.hyp ((field_T ..).trans (ho.horizon ha)) hh,ho⟩
theorem Shade.pull (he:Shade g) (h:Pushes M u f g):Shade f:=by
  apply (back_near h).frequently
  apply he.mono
  intro k hk
  have hv:=change_spec (inv M) (-act (inv M) u) k h.inverse.nonsingular
  exact ⟨hv.regular.mpr hk.1,hk.2.push h.inverse hv⟩
theorem Patch.shade (h:Patch f):Shade f:=by
  obtain ⟨m,he,hs,hn⟩:=h
  have h:Patch f:=⟨m,he,hs,hn⟩
  obtain ⟨M,u,g,ht,hd,_,ha⟩:=centerFrame hs.1 m
  exact ((h.push ht hd).still ha).pull ht

end Chambers.Hinge
