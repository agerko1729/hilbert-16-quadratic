import OneNarrow261
import RadialGeneric261

/-! At most two isolated orbits at a strong mark with
a generic leading part of degree zero and one direction. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Tests
open Chambers.Affine
open Chambers.Offset (Raw)
open Perturb (coefficients)
open FourCycles (Field Conjugacy DoubleParams Loop)
variable {p : Raw} {F H : Field} {f g : Coeff} {m : Plane} {M : Matrix2} {u : Plane} {r : ℝ}

def Ceiling (F : Field) (m : Plane) := (F.nest m).encard ≤ 2

theorem Narrow.ceiling (h : Narrow F m) : Ceiling F m :=
  (encard_le_one_iff_subsingleton.mpr h).trans (by norm_num)

theorem Ceiling.pull (b : Conjugacy F H) (h : Ceiling H (b.map m)) : Ceiling F m := by
  unfold Ceiling;rw [b.nest_count];exact h

theorem Ceiling.unpush (b : Pushes M u f g) (h : Ceiling (field g) (act M m+u)) :
    Ceiling (field f) m := Ceiling.pull b.conjugacy h

theorem Ceiling.unscale (hr : r≠0) (h : Ceiling (field (r • f)) m) : Ceiling (field f) m :=
  Ceiling.pull (clockChange f r hr) h

namespace Both
variable (w : (chart p).BothRoots)
include w in
theorem ceiling (hq : p.q<0 ∨ 1<p.q) (he : p.q≠ -1)
    (ha : p.B^2+4*(1-p.q)*p.C < 0) (hy : 0<m.2)
    (ht : tr p.make m≠0) : Ceiling (field p.make) m := by
  have hp := regular w hq he
  rw [←field_trace,spec] at ht
  have ht' : w.params.field.trace (w.change.map m) ≠ 0 := by
    rw [w.trace]
    exact div_ne_zero ht (mul_ne_zero (neg_ne_zero.mpr w.B_ne) w.hr.ne')
  have hy' : 0<(w.change.map m).2 := by rw [w.ordinate];exact div_pos hy w.hr
  apply Ceiling.unscale w.change.nz
  apply Ceiling.unpush (push w)
  rw [mat,Perturb.field_coefficients]
  by_cases hn : Narrow w.params.field (w.change.map m)
  · exact hn.ceiling
  exact (ChamberInputs.one_double_multiple hp hq (strong w ha) hy' ht' hn).1

end Both

namespace Strong
variable (h : Strong p)
include h

theorem ceiling_west (hb : p.B < 0) (he : vel p.make m=0) (hy : 0<m.2)
    (ht : tr p.make m≠0) : Ceiling (field p.make) m := by
  by_cases hg : p.g=0
  · exact (h.narrow_line hg he ht).ceiling
  rcases lt_or_gt_of_ne (mul_ne_zero h.polar hg) with hn|hn
  · have hw : 0 < p.N := by unfold Raw.N; rw [mul_assoc]; exact mul_pos_of_neg_of_neg hb hn
    exact (opposite_narrow hw h.q h.gap hy).ceiling
  by_cases hh : ((field p.make).nest m).Nonempty
  swap;exact (show Narrow _ _ from fun _ h _ _ => (hh ⟨_,h⟩).elim).ceiling
  obtain ⟨G,hG₀⟩ := hh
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
  exact Both.ceiling w h.q h.log h.gap hy ht

theorem ceiling_upper (he : vel p.make m=0) (hy : 0<m.2)
    (ht : tr p.make m≠0) : Ceiling (field p.make) m := by
  rcases lt_or_gt_of_ne h.mix with hb|hb
  · exact h.ceiling_west hb he hy ht
  have u := map_right p
  have hm : vel (right p).make (X m)=0 := by
    rw [←mx_formula,u.forward,Node.neg_vel,he,neg_zero,act_zero]
  have ht' : tr (right p).make (X m)≠0 := by rw [right_trace];exact neg_ne_zero.mpr ht
  have hh := h.mirror.ceiling_west (neg_neg_of_pos hb) hm hy ht'
  rw [←mx_formula] at hh
  apply Ceiling.unscale (by norm_num : (-1:ℝ) ≠ 0)
  simpa only [neg_one_smul] using Ceiling.unpush u hh

theorem ceiling (he : vel p.make m=0)
    (ht : tr p.make m≠0) : Ceiling (field p.make) m := by
  rcases lt_trichotomy 0 m.2 with hy|hy|hy
  · exact h.ceiling_upper he hy ht
  · have hh := congrArg Prod.snd he
    have hg : p.g=0 := by simpa [vel,hom,Raw.make,←hy] using hh
    exact (h.narrow_line hg he ht).ceiling
  have u := map_down p
  have hm : vel (down p).make (Y m)=0 := by rw [←my_formula,u.forward,he,act_zero]
  have ht' : tr (down p).make (Y m)≠0 := by rwa [down_trace]
  have hh := h.lower.ceiling_upper hm (neg_pos.mpr hy) ht'
  rw [←my_formula] at hh
  exact Ceiling.unpush u hh

end Strong
theorem rect_ceiling {f : Coeff} (h : Chart.Rect f)
    (hq : f 3<0 ∨ 1<f 3) (ha : (f 4)^2 + 4*(1-f 3)*f 5<0)
    (hj : f 3≠ -1) (hp : 1+2*f 3≠0) (hb : f 4≠0)
    (he : vel f m=0) (ht : tr f m≠0) : Ceiling (field f) m := by
  have hv : Strong (Binest.raw f) := ⟨hq,ha,hj,hp,hb⟩
  have hk := hv.ceiling (m:=m)
  rw [Binest.make_raw h] at hk
  exact hk he ht

end Chambers.Tests

namespace Chambers.Node.Elliptic
open Chambers.Affine
variable {f : Coeff} {m : Plane}

theorem Usable.ceiling (h : Usable f) (he : vel f m=0) (ht : tr f m≠0) :
    Tests.Ceiling (field f) m := by
  obtain ⟨A,u,g,_,hp,hg,hq,hd,hp',hj,hm⟩ := h
  have hpolar : 1+2*g 3≠0 := by intro he;apply hp';linarith only [he]
  have hz : vel g (act A m+u)=0 := by rw [hp.forward,he,act_zero]
  have ht' := (hp.eigenvalues m).1.trans_ne ht
  exact Tests.Ceiling.unpush hp (Tests.rect_ceiling hg hq hd hj hpolar hm hz ht')

theorem centered_ceiling (hf : f∈U) (hz : vel f 0=0) (ht : tr f 0≠0)
    (ha : angularTag f=1) (hl : leadingTag f=0) : Tests.Ceiling (field f) 0 := by
  have hi : ¬badInfinity f := fun h => (regular_iff _).mp hf (.inr (.inl h))
  have hm := (Capture.upper f hf).mark hf hz
  have hh : Tendsto (fun v : Plane => (Wheel.tilt f v,(0:Plane))) (𝓝 0) (𝓝 (f,0)) := by
    simpa [Wheel.tilt_base] using ((Wheel.tilt_cont f).prodMk (continuous_const (y:=(0:Plane)))).tendsto 0
  obtain ⟨v,hv,he⟩ := ((tilt_dense hi hl ha).and_eventually (hh.eventually hm)).exists
  have hz' : vel (Wheel.tilt f v) 0=0 := by simp [Wheel.tilt_vel,hz]
  change (sizes f 0).2≤2
  rw [←he hz']
  exact hv.ceiling hz' ((Wheel.tilt_trace f v).trans_ne ht)

theorem ceiling (hf : f∈U) (ha : angularTag f=1) (hl : leadingTag f=0) (m : Plane) :
    ((field f).nest m).encard≤2 := by
  by_cases ho : occupied f m
  swap
  · change (sizes f m).2≤2
    rw [not_ne_iff.mp (mt occupied_iff.mpr ho)]
    exact zero_le
  have hi : ¬badInfinity f := fun h => (regular_iff _).mp hf (.inr (.inl h))
  let g := change Id2 (-m) f
  have hg : g∈U := (Chambers.Affine.joined_change id_pos (-m) hf).target_mem
  have hw : Pushes Id2 (-m) f g := change_spec _ _ _ id_pos.ne'
  have he : act Id2 m+(-m)=0 := by simp [Id2,act]
  have ht : tr g 0≠0 := by rw [←he,(hw.eigenvalues _).1];exact occupied_trace hf ho
  have hz : vel g 0=0 := by nth_rw 1 [←he];rw [hw.forward,(occupied_focus ho).1,act_zero]
  obtain ⟨h₁,h₂⟩ := direct_tags hw hi id_pos
  have hc := centered_ceiling hg hz ht (h₂.symm.trans ha) (h₁.symm.trans hl)
  apply Tests.Ceiling.unpush hw;rw [he];exact hc

end Chambers.Node.Elliptic
