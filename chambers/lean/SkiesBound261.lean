import SkiesSkim261

/-! Trace limits during the finite secant step. -/
open Set
noncomputable section
namespace Chambers.Trine.Data.Roots
variable {w : Data} (h : w.Roots)
include h
theorem Wsplit : w.Wlimit=w.A^2-w.k*w.A*w.splitLine w.p := by
  rw [w.pole];unfold Wlimit splitLine;dsimp;field_simp [h.posA.ne'];ring
theorem Esplit : w.Elimit=w.v^2+w.k*w.v*w.splitLine w.r := by
  rw [w.mark];unfold Elimit splitLine;dsimp;field_simp [h.v.ne'];ring
end Chambers.Trine.Data.Roots

namespace Chambers.Skies.Trim
open Chambers.Affine Wheel
open Trine (Data)
variable (r : Trim)
def bound := (r.w.Wlimit-(r.w.A*r.t-r.u)*r.w.A*r.w.v)/(r.d+r.w.A*r.t)
def drop := min r.w.excess r.bound
def progress := r.crop r.drop

namespace Full
variable {r} (h : r.Full) {s : ℝ}
include h

theorem endW (s : ℝ) :
    (r.crop s).d=(1-r.w.v*r.e)*(s-r.w.Wlimit+(r.w.A*r.t-r.u)*(s+r.w.A*r.w.v)) := by
  rw [Data.Wtrace,(h.roots s).Wsplit,h.root.Wsplit,excess,←h.toOk.west,h.toOk.split]
  change r.X s-(r.A^2-r.k*r.A*(r.d*r.w.splitLine r.w.p))=_
  rw [h.toOk.te];unfold A k X a
  field_simp [h.toOk.dp.ne'];unfold d;ring

theorem endE (s : ℝ) :
    (r.crop s).U₂ (r.crop s).v=(1+r.w.A*r.e)*(r.w.Elimit-s+(r.w.v*r.t+r.u)*(s+r.w.A*r.w.v)) := by
  rw [Data.Etrace,(h.roots s).Esplit,h.root.Esplit,excess,←h.toOk.east,h.toOk.split]
  change r.v^2+r.k*r.v*(r.d*r.w.splitLine r.w.r)-r.X s=_
  rw [h.toOk.te];unfold v k X a
  field_simp [h.toOk.dp.ne'];unfold d;ring

theorem slope : 0<r.d+r.w.A*r.t := add_pos_of_pos_of_nonneg h.toOk.dp (mul_nonneg h.root.posA.le h.toOk.tc)
theorem rateW (s : ℝ) : (r.crop s).d=(1-r.w.v*r.e)*(r.d+r.w.A*r.t)*(s-r.bound) := by
  rw [h.endW s];unfold bound
  field_simp [h.slope.ne'];unfold d;ring

theorem touches : (r.crop r.bound).Left := (h.roots _).weak_west (by rw [h.rateW,sub_self,mul_zero])
theorem threshold : r.w.B*r.w.C<r.bound := by
  have hp := ((h.roots _).left_needs h.touches).1
  rw [h.toOk.phase] at hp
  exact sub_pos.mp (pos_of_mul_pos_right hp (mul_pos h.toOk.ap h.toOk.dp).le)
theorem offset : 0≤r.w.A*r.t-r.u := sub_nonneg.mpr (h.toOk.span.trans (mul_le_mul_of_nonneg_right h.root.hA.le h.toOk.tc))
theorem below : r.bound≤r.w.Wlimit := by
  have hp := (mul_pos h.root.posB h.root.hC).trans h.threshold
  have hx := h.endW r.bound
  rw [h.rateW,sub_self,mul_zero] at hx
  have hy := (mul_eq_zero.mp hx.symm).resolve_left (sub_pos.mpr h.toOk.ev).ne'
  linarith only [hy,mul_nonneg h.offset (add_pos hp (mul_pos h.root.posA h.root.v)).le]
theorem drop_pos (hh : r.w.Left) : 0<r.drop := by
  have hv := mul_pos h.root.posB h.root.hC
  exact lt_min (add_pos (h.root.left_needs hh).1 hv) (hv.trans h.threshold)
theorem rateE (hs : 0<s) (he : s≤r.w.excess) (ht : 0<r.w.U₂ r.w.v) :
    0<(r.crop s).U₂ (r.crop s).v := by
  rw [h.endE s]
  apply mul_pos h.toOk.ea
  rw [Data.Etrace] at ht
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr (he.trans_lt (sub_pos.mp ht)))
    (mul_nonneg (add_nonneg (mul_nonneg h.root.v.le h.toOk.tc) h.toOk.uc)
      (add_pos hs (mul_pos h.root.posA h.root.v)).le)
end Full
end Chambers.Skies.Trim