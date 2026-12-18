import SkiesFirst261
import TraceFrame261
import TraceLift261
import BinestCarry261

/-! A pair of marked trace signs lifts through every ordinary
trace wall encountered between the two extreme marks. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Trine.Data
open Chambers.Affine Wheel Skies Chart
def target (w : Data) : TraceWall.S := (w.f,w.p,w.r)
def Left (w : Data) := Tests.Present (field w.f) w.p
def Right (w : Data) := Tests.Present (field w.f) w.r

namespace Roots
variable {w : Data} (h : w.Roots) {p : Plane} {a b t : ℝ}
include h

theorem west_sign : tr w.f w.p=w.d/w.A := (eq_div_iff h.posA.ne').mpr (by rw [mul_comm,h.tp])
theorem east_sign : tr w.f w.r=w.U₂ w.v/w.v := (eq_div_iff h.v.ne').mpr (by rw [mul_comm,h.tv])

theorem wall (hp : 0<w.gate') (hc : ¬circuit w.f)
    (ha : a≠0) (hb : b≠0) (h₁ : 0 ≤ a*w.d) (h₂ : 0 ≤ b*w.U₂ w.v) :
    w.target∈TraceWall.locus a b := by
  have hu : ∀ x ∈ TraceWall.weak w.f, x=w.p ∨ x=w.r := by
    intro x hx;apply h.focus hp hx.1;rw [hx.2.2];linarith only [hx.2.1]
  have hv : TraceWall.Fair w.f := by
    apply TraceWall.fair h.regular_roots h.chart.infty.1 (h.no_neutral hp) hc
    intro x hx
    rcases hu _ hx with rfl|rfl
    · exact (h.first_west hx.2.2).ne'
    exact (h.first_east hx.2.2).ne
  have hx : 0 ≤ a*tr w.f w.p := by rw [h.west_sign,←mul_div_assoc];exact div_nonneg h₁ h.posA.le
  have hy : 0 ≤ b*tr w.f w.r := by rw [h.east_sign,←mul_div_assoc];exact div_nonneg h₂ h.v.le
  refine ⟨h.regular_roots,h.chart.infty.1,hv,⟨h.zn.1,hx,h.marked.1.2,ha⟩,
    ⟨h.zn.2.2,hy,h.marked.2.2.2,hb⟩,?_,hu⟩
  exact fun he => ((neg_neg_of_pos h.posA).trans h.v).ne (congrArg Prod.fst he)

theorem left_needs (hl : w.Left) : 0<w.phase ∧ w.d≤0 := by
  rcases hl with ht|⟨K,hG,hs⟩
  · rw [field_trace] at ht
    have hd : w.d=0 := by rw [←h.tp,ht,mul_zero]
    refine ⟨?_,hd.le⟩
    unfold phase tilt₀ m N
    have he := mul_lt_mul h.hA (h.hB.trans h.hA).le h.hC h.posA.le
    linarith only [hd,he,mul_pos (mul_pos h.posK (sub_pos.mpr h.hA)) (sub_pos.mpr (h.hB.trans h.hA))]
  obtain ⟨hh,hp,_⟩ := h.west_need hG hs
  exact ⟨hh,hp.le⟩

theorem right_needs (hr : w.Right) : 0<w.phase ∧ 0≤w.U₂ w.v := by
  rcases hr with ht|⟨K,hG,hs⟩
  · rw [field_trace] at ht
    have hd : w.U₂ w.v=0 := by rw [←h.tv,ht,mul_zero]
    refine ⟨?_,hd.ge⟩
    unfold phase tilt₀ m N
    unfold U₂ N at hd
    linarith only [hd,sq_pos_of_pos h.v,mul_pos h.posK (sq_pos_of_pos h.v),
      mul_pos (mul_pos (sub_pos.mpr h.k) h.posB) h.hC,mul_pos (mul_pos h.posK (add_pos h.posB h.hC)) h.v]
  obtain ⟨hh,hp,_⟩ := h.east_need hG hs
  exact ⟨hh,hp.le⟩

theorem dual_wall (ha : w.Left) (hb : w.Right) : w.target∈TraceWall.locus (-1) 1 := by
  obtain ⟨hr,ht⟩ := h.left_needs ha
  have hp := h.after_gate hr.le
  exact h.wall hp (h.no_circuit hp (fun _ _ => ha) (fun _ _ => hb)) (by norm_num) one_ne_zero
    (by simpa using ht) (by simpa using (h.right_needs hb).2)

theorem lift_shear (ht : 0≤t) (hu : Tests.Present (field w.f) p) (hp : vel w.f p=0 ∧ 0<det w.f p)
    (hs : handed w.f p ≤ 0) (htr : 0 < tr w.f p * tr (w.skew t).f p) :
    Tests.Present (field (w.skew t).f) p := by
  have hz : zeros (w.skew t).f = zeros w.f := by rw [h.tilt,Tilt.fixed]
  have hd : 0 < det (w.skew t).f p := by rw [h.tilt,Tilt.index];exact hp.2
  apply Binest.carry hu hp.1 htr (hz.symm.subset hp.1) hd (h.turn t).regular_roots (h.turn t).chart.infty.1
  intro K hK q hq
  refine ⟨fun he => hK.sole hq (hz.subset he),mul_nonneg_of_nonpos_of_nonpos hs ?_⟩
  rw [h.tilt,wedge_flip,vel,vel,Tilt.sign]
  exact neg_nonpos.mpr (mul_nonneg ht (sq_nonneg _))

theorem skew_left (hl : w.Left) (ht : 0 ≤ t) (hd : w.d+t ≤ 0) : (w.skew t).Left := by
  have hu : tr (w.skew t).f w.p = (w.d+t)/w.A := (h.turn t).west_sign
  rcases hd.eq_or_lt with hd|hd
  · left;rw [field_trace,w.skew_p,hu,hd,zero_div]
  have ha : tr w.f w.p<0 := by rw [h.west_sign];exact div_neg_of_neg_of_pos (by linarith only [ht,hd]) h.posA
  have hb : tr (w.skew t).f w.p<0 := hu.trans_lt (div_neg_of_neg_of_pos hd h.posA)
  apply h.lift_shear ht hl h.marked.1 _ (mul_pos_of_neg_of_neg ha hb)
  have hv : 0<w.p.2 := by rw [w.pole]; exact one_div_pos.mpr h.posA
  rw [handed,Tilt.hand h.chart.1]; exact mul_nonpos_of_nonpos_of_nonneg ha.le hv.le

theorem skew_right (hl : w.Right) (ht : 0 ≤ t) (hd : t ≤ w.U₂ w.v) : (w.skew t).Right := by
  have hu : tr (w.skew t).f w.r = (w.U₂ w.v-t)/w.v := by
    have he := (h.turn t).east_sign
    change tr (w.skew t).f w.r = (w.skew t).U₂ w.v/w.v at he
    rwa [w.skew_rate] at he
  rcases hd.eq_or_lt with hd|hd
  · left;rw [field_trace,w.skew_r,hu,←hd,sub_self,zero_div]
  have ha : 0<tr w.f w.r := by rw [h.east_sign];exact div_pos (ht.trans_lt hd) h.v
  have hb : 0<tr (w.skew t).f w.r := (div_pos (sub_pos.mpr hd) h.v).trans_eq hu.symm
  apply h.lift_shear ht hl h.marked.2.2 _ (mul_pos ha hb)
  have hv : w.r.2 < 0 := by rw [w.mark]; exact div_neg_of_neg_of_pos (by norm_num) h.v
  rw [handed,Tilt.hand h.chart.1]; exact mul_nonpos_of_nonneg_of_nonpos ha.le hv.le

end Roots
end Chambers.Trine.Data
