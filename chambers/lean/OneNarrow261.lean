import OpposedTest261
import OtherMark261

/-! Opposite traces force at most one isolated orbit around the
    specified equilibrium. This argument permits a zero vertical
    constant in the rectangular chart. -/
open Set
noncomputable section
namespace Chambers.Tests
open Chambers.Affine
open Chambers.Offset (Raw)
open Perturb (coefficients)
open FourCycles (DoubleParams Loop)
variable {p : Raw} {m : Plane}

theorem Narrow.of_shape {v : DoubleParams} (hc : Line.Shape v)
    (ht : v.field.trace m≠0) : Narrow v.field m := by
  by_cases h : (v.field.nest m).Nonempty
  · exact hc.nest h ht
  exact fun _ hx _ _ => (h ⟨_,hx⟩).elim

theorem line_narrow (hg : p.g=0) (hq : p.q≠0) (hq' : p.q≠1) (hB : p.B≠0) (hC : p.C≠0)
    (hm : vel p.make m=0) (ht : tr p.make m≠0) : Narrow (field p.make) m := by
  by_cases hd : p.d=0
  · rw [spec]
    intro G hG _ _
    obtain ⟨z,hz,hn,⟨T,hT,hper⟩,_⟩ := hG.1.1
    let L : Loop (chart p).field := ⟨z,hz,hn,T,hT,hper⟩
    obtain ⟨s,hs⟩ := FourCycles.Perko.Chart.damping_zero L
    have hh : (L.z s).2≠0 := by
      rcases FourCycles.Perko.Chart.half_plane L with h|h
      · exact (h s).ne'
      exact (h s).ne
    change p.d+p.B*(L.z s).2 - (1+2*p.q)*p.g/(L.z s).2=0 at hs
    rw [hd,hg,zero_add,mul_zero,zero_div,sub_zero] at hs
    exact (mul_ne_zero hB hh hs).elim
  have hxy : Line.xy p.make := ⟨hg,rfl,rfl,rfl,rfl,rfl⟩
  let s := (p.make 1)⁻¹
  have hs : s≠0 := inv_ne_zero hd
  have h := hxy.normal hd hB
  let n := act (Line.linear p.make) m + 0
  have hm' : vel (Line.target p.make) n=0 := by
    rw [h.forward,vel,smul_hom,←vel,hm,smul_zero,act_zero]
  have ht' : tr (Line.target p.make) n≠0 := by
    rw [(h.eigenvalues m).1,smul_tr]
    exact mul_ne_zero hs ht
  let v : DoubleParams := ⟨p.q,p.C/p.B^2,0,-p.e/(p.d*p.B),p.j/p.d^2⟩
  have hv : field (Line.target p.make)=v.field := Line.form_field _ _ _ _
  have hc : Line.Shape v := ⟨rfl,hq,sub_ne_zero.mpr hq'.symm,div_ne_zero hC (pow_ne_zero _ hB)⟩
  apply Narrow.unscale hs
  apply Narrow.unpush h
  rw [←field_eval,hv] at hm'
  rw [←field_trace,hv] at ht'
  rw [hv]
  exact Narrow.of_shape hc ht'

theorem opposite_narrow (hn : 0 < p.N) (hq : p.q < 0 ∨ 1 < p.q)
    (ha : p.B^2+4*(1-p.q)*p.C < 0) (hy : 0 < m.2) :
    Narrow (field p.make) m := by
  obtain ⟨w⟩ := roots hn
  rw [spec]
  have hh : w.params.oneDirection := by
    refine ⟨div_pos w.hr w.hs,hq,?_,?_⟩
    · intro e
      change p.q = -(1/2) at e
      have h : 1+2*p.q ≠ 0 := w.P_ne
      apply h; linarith
    change 1+4*(1-p.q)*(p.C/p.B^2)<0
    have hB : p.B ≠ 0 := w.B_ne
    rw [show 1+4*(1-p.q)*(p.C/p.B^2) = (p.B^2+4*(1-p.q)*p.C)/p.B^2 by field_simp]
    exact div_neg_of_neg_of_pos ha (sq_pos_of_ne_zero hB)
  exact Narrow.pull w.change (ChamberInputs.one_opposite_unique hh (Roots.mot w hy))

namespace Both
variable (w : (chart p).BothRoots)
include w in
theorem narrow (hq : p.q<0 ∨ 1<p.q) (he : p.q≠ -1)
    (ha : p.B^2+4*(1-p.q)*p.C < 0) (hm : vel p.make m=0) (hy : 0<m.2)
    (ht : tr p.make m≠0) (hr : Opposed p.make m) : Narrow (field p.make) m := by
  have hs := (hr.scale w.change.nz).push (push w)
  rw [mat] at hs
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
  obtain ⟨n,hn',_,hne,ht⟩ := ChamberInputs.Other.companion hp hq (strong w ha)
    (w.change.equilibrium hm) hy' ht' hn
  have hi := hs n (by rwa [←field_eval,Perturb.field_coefficients]) hne
  rw [←field_trace,←field_trace,Perturb.field_coefficients] at hi
  exact hi.not_ge ht

end Both

namespace Strong
variable (h : Strong p)
include h

theorem narrow_line (hg : p.g=0) (he : vel p.make m=0) (ht : tr p.make m≠0) :
    Narrow (field p.make) m := by
  have hq : p.q≠0 := by rcases h.q with h|h <;> linarith
  have hq' : p.q≠1 := by rcases h.q with h|h <;> linarith
  have hC : p.C≠0 := by
    have ha := h.gap
    intro e
    rw [e,mul_zero,add_zero] at ha
    exact ha.not_ge (sq_nonneg _)
  exact line_narrow hg hq hq' h.mix hC he ht

theorem narrow_west (hb : p.B < 0) (he : vel p.make m=0) (hy : 0<m.2)
    (ht : tr p.make m≠0) (hr : Opposed p.make m) : Narrow (field p.make) m := by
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
  exact Both.narrow w h.q h.log h.gap he hy ht hr hG₀ hH₀

theorem narrow_upper (he : vel p.make m=0) (hy : 0<m.2)
    (ht : tr p.make m≠0) (hr : Opposed p.make m) : Narrow (field p.make) m := by
  rcases lt_or_gt_of_ne h.mix with hb|hb
  · exact h.narrow_west hb he hy ht hr
  have u := map_right p
  have hr' : Opposed (-p.make) m := by simpa using hr.scale (by norm_num : (-1:ℝ) ≠ 0)
  have hx := hr'.push u
  rw [mx_formula] at hx
  have hm : vel (right p).make (X m)=0 := by
    rw [←mx_formula,u.forward,Node.neg_vel,he,neg_zero,act_zero]
  have ht' : tr (right p).make (X m)≠0 := by rw [right_trace];exact neg_ne_zero.mpr ht
  have hh := h.mirror.narrow_west (neg_neg_of_pos hb) hm hy ht' hx
  rw [←mx_formula] at hh
  apply Narrow.unscale (by norm_num : (-1:ℝ) ≠ 0)
  simpa only [neg_one_smul] using Narrow.unpush u hh

theorem narrow (he : vel p.make m=0)
    (ht : tr p.make m≠0) (hr : Opposed p.make m) : Narrow (field p.make) m := by
  rcases lt_trichotomy 0 m.2 with hy|hy|hy
  · exact h.narrow_upper he hy ht hr
  · have hh := congrArg Prod.snd he
    have hg : p.g=0 := by simpa [vel,hom,Raw.make,←hy] using hh
    exact h.narrow_line hg he ht
  have u := map_down p
  have hx := hr.push u
  rw [my_formula] at hx
  have hm : vel (down p).make (Y m)=0 := by rw [←my_formula,u.forward,he,act_zero]
  have ht' : tr (down p).make (Y m)≠0 := by rwa [down_trace]
  have hh := h.lower.narrow_upper hm (neg_pos.mpr hy) ht' hx
  rw [←my_formula] at hh
  exact Narrow.unpush u hh

end Strong
theorem rect_narrow {f : Coeff} (h : Chart.Rect f)
    (hq : f 3<0 ∨ 1<f 3) (ha : (f 4)^2 + 4*(1-f 3)*f 5<0)
    (hj : f 3≠ -1) (hp : 1+2*f 3≠0) (hb : f 4≠0)
    (he : vel f m=0) (ht : tr f m≠0) (hr : Opposed f m) : Narrow (field f) m := by
  have hv : Strong (Binest.raw f) := ⟨hq,ha,hj,hp,hb⟩
  have hk := hv.narrow (m:=m)
  rw [Binest.make_raw h] at hk
  exact hk he ht hr

end Chambers.Tests
