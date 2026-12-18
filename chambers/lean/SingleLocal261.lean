import SingleFall261
open Set
noncomputable section
namespace Chambers.Tests
open Chambers.Affine
open Chambers.Offset (Raw)
variable {p : Raw} {m : Plane}
def Upper (p : Raw) (m : Plane) := ∀n,vel p.make n=0 → 0<n.2 → n≠m → tr p.make n*tr p.make m<0
namespace Both
variable (w : (chart p).BothRoots)
include w in
theorem local_narrow (hq : p.q<0 ∨ 1<p.q) (he : p.q≠ -1)
    (ha : p.B^2+4*(1-p.q)*p.C < 0) (hm : vel p.make m=0) (hy : 0<m.2)
    (ht : tr p.make m≠0) (hr : Upper p m) : Narrow (field p.make) m := by
  have hp := regular w hq he
  rw [←field_eval,spec] at hm
  rw [←field_trace,spec] at ht
  have ht' : w.params.field.trace (w.change.map m) ≠ 0 := by
    rw [w.trace]
    exact div_ne_zero ht (mul_ne_zero (neg_ne_zero.mpr w.B_ne) w.hr.ne')
  have hy' : 0<(w.change.map m).2 := by rw [w.ordinate];exact div_pos hy w.hr
  apply Narrow.unscale w.change.nz
  apply Narrow.unpush (push w)
  rw [mat,Perturb.field_coefficients]
  by_contra hn
  obtain ⟨k,hk,hy'',hne,ht⟩ := ChamberInputs.Other.companion hp hq (strong w ha)
    (w.change.equilibrium hm) hy' ht' hn
  obtain ⟨n,rfl⟩ := w.change.map.surjective k
  have hz : vel p.make n=0 := by
    have h := (Wheel.frame_zeros (push w) n)
    rw [mat] at h
    change vel (Perturb.coefficients w.params.field) _=0 ↔ vel (w.change.scale • p.make) n=0 at h
    rw [←field_eval,Perturb.field_coefficients] at h
    have hv := h.mp hk
    rw [vel,smul_hom,smul_eq_zero] at hv
    exact hv.resolve_left w.change.nz
  rw [w.ordinate] at hy''
  have hi := hr n hz ((div_pos_iff_of_pos_right w.hr).mp hy'') (fun e => hne (by rw [e]))
  rw [←field_trace,←field_trace,spec] at hi
  rw [w.trace,w.trace,div_mul_div_comm,←pow_two] at ht
  exact ht.not_gt (div_neg_of_neg_of_pos hi (sq_pos_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr w.B_ne) w.hr.ne')))

end Both

namespace Strong
variable (h : Strong p)
include h


theorem local_west (hb : p.B < 0) (he : vel p.make m=0) (hy : 0<m.2)
    (ht : tr p.make m≠0) (hr : Upper p m) : Narrow (field p.make) m := by
  by_cases hg : p.g=0
  · exact h.narrow_line hg he ht
  rcases lt_or_gt_of_ne (mul_ne_zero h.polar hg) with hn|hn
  · have hw : 0 < p.N := by unfold Raw.N; rw [mul_assoc]; exact mul_pos_of_neg_of_neg hb hn
    exact opposite_narrow hw h.q h.gap hy
  intro G hG₀ H hH₀
  have hG := hG₀.1.1
  have hs := hG₀.2.2
  rw [spec] at hG
  obtain ⟨z,hz,hz',⟨T,hT,hper⟩,e⟩ := hG
  let L : FourCycles.Loop (chart p).field := ⟨z,hz,hz',T,hT,hper⟩
  have hl : ∀ t, 0 < (L.z t).2 := by
    rcases FourCycles.Perko.Chart.half_plane L with hl|hl
    · exact hl
    obtain ⟨s,hs⟩ := (FourCycles.Perko.Chart.frame.surrounds_level
      (show FourCycles.Surrounds (range L.z) m from e.symm ▸ hs)).2
    simp only [FourCycles.Perko.Chart.height] at hs
    exact ((hl s).not_gt (hy.trans hs)).elim
  obtain ⟨w⟩ := FourCycles.Perko.Chart.positive_pair L hl hb hn
  exact Both.local_narrow w h.q h.log h.gap he hy ht hr hG₀ hH₀

theorem local_upper (he : vel p.make m=0) (hy : 0<m.2)
    (ht : tr p.make m≠0) (hr : Upper p m) : Narrow (field p.make) m := by
  rcases lt_or_gt_of_ne h.mix with hb|hb
  · exact h.local_west hb he hy ht hr
  have u := map_right p
  have hx : Upper (right p) (X m) := by
    intro q hq ht hh
    obtain ⟨n,rfl⟩ := Wheel.surj_frame u q
    rw [mx_formula] at ht hh ⊢
    rw [right_trace,right_trace,neg_mul_neg]
    have he : vel (-p.make) n=0 := (Wheel.frame_zeros u _).mp hq
    rw [Node.neg_vel,neg_eq_zero] at he
    exact hr n he ht (fun e => hh (by rw [e]))
  have hm : vel (right p).make (X m)=0 := by
    rw [←mx_formula,u.forward,Node.neg_vel,he,neg_zero,act_zero]
  have ht' : tr (right p).make (X m)≠0 := by rw [right_trace];exact neg_ne_zero.mpr ht
  have hh := h.mirror.local_west (neg_neg_of_pos hb) hm hy ht' hx
  rw [←mx_formula] at hh
  apply Narrow.unscale (by norm_num : (-1:ℝ) ≠ 0)
  simpa only [neg_one_smul] using Narrow.unpush u hh

end Strong
end Chambers.Tests