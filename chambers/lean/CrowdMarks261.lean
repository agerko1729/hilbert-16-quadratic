import CrowdMotion261
import CrowdDark261

open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Offset (Raw)
open Tests (X right At)
variable {p : Raw} {m s : Plane} {a b : ℝ} {f : Coeff}

structure Model (p : Raw) : Prop where
  lo : 0<p.q
  hi : p.q<1
  gap : p.B^2+4*(1-p.q)*p.C<0

theorem Model.make (hinf : ¬badInfinity p.make) (ht : leadingTag p.make=2) (hh : angularTag p.make=1) :
    Model p := by
  have hd := (infinity_regular_iff _).mp hinf
  have ha : ¬0<delta p.make := by
    intro he
    have hv : angularTag p.make=3 := ite_eq_left he
    omega
  have hu : delta p.make<0 := (le_of_not_gt ha).lt_of_ne hd.2
  rw [show delta p.make=(1-p.q)^2*(p.B^2+4*(1-p.q)*p.C) by simp [delta,Binary.delta,Raw.make];ring] at hu
  have hk := neg_of_mul_neg_right hu (sq_nonneg _)
  have hl := Binary.definite_iff.mp ht 1 0 (.inl one_ne_zero)
  have hc := Binary.definite_iff.mp ht 0 1 (.inr one_ne_zero)
  simp [Raw.make,Binary.halfJac] at hl hc
  have hb := pos_of_mul_neg_left (show 4*(1-p.q)*p.C<0 by linarith only [hk,sq_nonneg p.B]) hc.le
  exact ⟨hl,show p.q<1 by linarith only [hb],hk⟩

theorem TurnBase.model (h : TurnBase f a b) : Model (seen a f) := by
  have hg := Node.Elliptic.direct_tags h.push h.inf h.direct
  exact Model.make (mt h.push.inverse.infinity h.inf) (hg.1.symm.trans h.degree) (hg.2.symm.trans h.dir)

theorem Model.oval (h : Model p) (hg : 0<p.g) : Oval p := ⟨h.lo,h.hi,h.gap,hg⟩
theorem Model.mirror (h : Model p) : Model (right p) := ⟨h.lo,h.hi,by simpa [right] using h.gap⟩

theorem Full.rev (h : Full f) : Full (-f) := by
  intro m n he;exact h m n (fun z hz=>he _ (by rw [Node.neg_vel,hz,neg_zero]))

theorem raw_clear (ho : Oval p) (hs : SimpleZeros p.make) (ha : At p.make m) (hy : 0<m.2)
    (hz : vel p.make s=0) (hd : det p.make s<0) (hu : 0<s.2) (hf : Dark p.make m ∨ p.B≤0) :
    Clear p.make m := by
  obtain ⟨M,hM,k,he⟩ := unit_frame ho
  apply Clear.pull k
  have h₁ : vel (unit p).make (short p s)=0 := by rw [←he,k.forward,hz,act_zero]
  have h₂ : det (unit p).make (short p s)<0 := by rw [←he,(k.eigenvalues s).2];exact hd
  have h₃ : 0<(act M m+0).2 := by rw [he];exact div_pos hy ho.offset
  apply raw_one (unit_oval ho) (Wheel.simple_push k hs) rfl (ha.push k) h₃ h₁ h₂ (div_pos hu ho.offset)
  exact hf.imp (fun x=>x.push k) (fun x=>mul_nonpos_of_nonpos_of_nonneg x ho.offset.le)

theorem reversed_tilt (ho : Model p) (hg : p.g<0) (hv : Full p.make)
    (ha : At p.make m) (hy : 0<m.2) (ht : 0<tr p.make m) : 0≤p.B := by
  by_contra! hb
  have hm := ha.mirror
  have hn : tr (right p).make (X m)<0 := by rw [Tests.right_trace];exact neg_neg_of_pos ht
  have hp : Oval (right p) := ho.mirror.oval (neg_pos.mpr hg)
  apply absent hp (neg_pos.mpr hb) (hv.rev.push (Tests.map_right p)) hm.zero hy hn
  exact carries_iff.mpr (hm.showUp.resolve_left (fun he=>hn.ne ((field_trace _ _).symm.trans he)))

theorem mark_clear (ho : Model p) (hg : p.g≠0) (hs : SimpleZeros p.make) (ha : At p.make m) (hy : 0<m.2)
    (hz : vel p.make s=0) (hd : det p.make s<0) (hu : 0<s.2) (hf : Dark p.make m)
    (hb : p.g<0 → 0≤p.B) : Clear p.make m := by
  rcases lt_or_gt_of_ne hg with hg|hg
  swap
  · exact raw_clear (ho.oval hg) hs ha hy hz hd hu (.inl hf)
  have k := Tests.map_right p
  apply Clear.rev
  apply Clear.pull k
  rw [Tests.mx_formula]
  apply raw_clear (ho.mirror.oval (neg_pos.mpr hg)) (Wheel.simple_push k (Wheel.simple_rev hs)) ha.mirror hy
    (s:=X s) _ _ hu (.inr (neg_nonpos.mpr (hb hg)))
  · rw [←Tests.mx_formula,k.forward,Node.neg_vel,hz,neg_zero,act_zero]
  rwa [Tests.right_det]

theorem mark_check (ho : Model p) (hg : p.g≠0) (hb : p.B≠0) (hv : Full p.make)
    (ha : At p.make m) (hy : 0<m.2) : Check p.make m := by
  rcases lt_or_gt_of_ne hg with hg|hg
  swap
  · exact robust_clean (ho.oval hg) hv hb ha.zero hy
  have k := Tests.map_right p
  apply Check.rev
  apply Check.pull k
  rw [Tests.mx_formula]
  exact robust_clean (ho.mirror.oval (neg_pos.mpr hg)) (hv.rev.push k) (neg_ne_zero.mpr hb) ha.mirror.zero hy
end Chambers.Fence.Crowd
