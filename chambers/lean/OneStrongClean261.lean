import BothClean261
import RawLineClean261
import OppClean261
import TestFirst261

/-! One real direction in the rectangular chart. Robust orbit
    persistence excludes every neutral contact at the given mark. -/
open Set
noncomputable section
namespace Chambers.Tests
open Chambers.Affine
open Chambers.Offset (Raw)
variable {p : Raw} {m : Plane}

structure Strong (p : Raw) : Prop where
  q : p.q<0 ∨ 1<p.q
  gap : p.B^2+4*(1-p.q)*p.C<0
  log : p.q≠ -1
  polar : 1+2*p.q ≠ 0
  mix : p.B≠0

namespace Strong
variable (h : Strong p)
include h

theorem line (hg : p.g=0) (he : vel p.make m=0) (ht : tr p.make m≠0) :
    Clean (field p.make) m := by
  have hq : p.q≠0 := by rcases h.q with h|h <;> linarith
  have hq' : p.q≠1 := by rcases h.q with h|h <;> linarith
  have hC : p.C≠0 := by
    have ha := h.gap
    intro e
    rw [e,mul_zero,add_zero] at ha
    exact ha.not_ge (sq_nonneg _)
  exact line_clean hg hq hq' h.mix hC he ht

theorem west (hb : p.B < 0) (he : vel p.make m=0) (hy : 0<m.2)
    (ht : tr p.make m≠0) (hr : Robust p.make m) : Clean (field p.make) m := by
  by_cases hg : p.g=0
  · exact h.line hg he ht
  rcases lt_or_gt_of_ne (mul_ne_zero h.polar hg) with hn|hn
  · have hw : 0 < p.N := by unfold Raw.N; rw [mul_assoc]; exact mul_pos_of_neg_of_neg hb hn
    exact opposite_clean hw h.q h.gap he hy
  intro G hs P x hP
  have hG := hP.1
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
  exact Both.clean w h.q h.log h.gap he hy ht hr G hs P x hP

theorem mirror : Strong (right p) :=
  ⟨h.q,by simpa [right] using h.gap,h.log,h.polar,neg_ne_zero.mpr h.mix⟩
theorem lower : Strong (down p) :=
  ⟨h.q,by simpa [down] using h.gap,h.log,h.polar,neg_ne_zero.mpr h.mix⟩

theorem upper (he : vel p.make m=0) (hy : 0<m.2)
    (ht : tr p.make m≠0) (hr : Robust p.make m) : Clean (field p.make) m := by
  rcases lt_or_gt_of_ne h.mix with hb|hb
  · exact h.west hb he hy ht hr
  have u := map_right p
  have hr' : Robust (-p.make) m := by simpa using hr.scale (by norm_num : (-1:ℝ) ≠ 0)
  have hx := hr'.push u
  rw [mx_formula] at hx
  have hm : vel (right p).make (X m)=0 := by
    rw [←mx_formula,u.forward,Node.neg_vel,he,neg_zero,act_zero]
  have ht' : tr (right p).make (X m)≠0 := by rw [right_trace];exact neg_ne_zero.mpr ht
  have hh := h.mirror.west (neg_neg_of_pos hb) hm hy ht' hx
  rw [←mx_formula] at hh
  apply Clean.unscale (by norm_num : (-1:ℝ) ≠ 0)
  simpa only [neg_one_smul] using Clean.unpush u hh

theorem clean (he : vel p.make m=0)
    (ht : tr p.make m≠0) (hr : Robust p.make m) : Clean (field p.make) m := by
  rcases lt_trichotomy 0 m.2 with hy|hy|hy
  · exact h.upper he hy ht hr
  · have hh := congrArg Prod.snd he
    have hg : p.g=0 := by simpa [vel,hom,Raw.make,←hy] using hh
    exact h.line hg he ht
  have u := map_down p
  have hx := hr.push u
  rw [my_formula] at hx
  have hm : vel (down p).make (Y m)=0 := by rw [←my_formula,u.forward,he,act_zero]
  have ht' : tr (down p).make (Y m)≠0 := by rwa [down_trace]
  have hh := h.lower.upper hm (neg_pos.mpr hy) ht' hx
  rw [←my_formula] at hh
  exact Clean.unpush u hh

end Strong
theorem rect_clean {f : Coeff} (h : Chart.Rect f)
    (hq : f 3<0 ∨ 1<f 3) (ha : (f 4)^2 + 4*(1-f 3)*f 5<0)
    (hj : f 3≠ -1) (hp : 1+2*f 3≠0) (hb : f 4≠0)
    (he : vel f m=0) (ht : tr f m≠0) (hr : Robust f m) : Clean (field f) m := by
  have hv : Strong (Binest.raw f) := ⟨hq,ha,hj,hp,hb⟩
  have hk := hv.clean (m:=m)
  rw [Binest.make_raw h] at hk
  exact hk he ht hr

end Chambers.Tests
