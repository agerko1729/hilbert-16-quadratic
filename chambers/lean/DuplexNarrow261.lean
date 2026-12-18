import DuplexEnergy261

/-! The sharp one-direction same-stability bound applies
without hyperbolicity of the limit cycles. -/
open Set
noncomputable section
namespace Chambers.Tests
open Chambers.Affine
open Chambers.Offset (Raw)
open FourCycles (Loop)
variable {p : Raw} {m : Plane} {f g : Coeff} {M : Matrix2} {u : Plane} {r : ℝ}

def Uniform (f : Coeff) (m : Plane) :=
  0<det f m ∧ ∃ n, m≠n ∧ vel f n=0 ∧ 0<det f n ∧ 0<tr f n*tr f m

theorem Uniform.push (h : Uniform f m) (b : Pushes M u f g) : Uniform g (act M m+u) := by
  obtain ⟨hd,n,hn,hz,he,ht⟩ := h
  exact ⟨(b.eigenvalues _).2.symm ▸ hd,act M n+u,b.conjugacy.map.injective.ne hn,
    (by rw [b.forward,hz,act_zero]),(b.eigenvalues _).2.symm ▸ he,
    by rw [(b.eigenvalues _).1,(b.eigenvalues _).1];exact ht⟩

theorem Uniform.scale (h : Uniform f m) (hr : r≠0) : Uniform (r • f) m := by
  obtain ⟨hd,n,hn,hz,he,ht⟩ := h
  have hh := sq_pos_of_ne_zero hr
  exact ⟨(by rw [smul_det];exact mul_pos hh hd),n,hn,(by rw [vel,smul_hom,←vel,hz,smul_zero]),
    (by rw [smul_det];exact mul_pos hh he),
    by rw [smul_tr,smul_tr,mul_mul_mul_comm,←pow_two];exact mul_pos hh ht⟩

namespace Both
variable (w : (chart p).BothRoots)
include w

theorem uniform (hb : p.B<0) (hq : p.q<0 ∨ 1<p.q) (he : p.q≠ -1)
    (ha : p.B^2+4*(1-p.q)*p.C < 0) (hm : vel p.make m=0) (hy : 0<m.2)
    (ht : tr p.make m≠0) (hr : Uniform p.make m) : Narrow (field p.make) m := by
  obtain ⟨hd,n,hn,hz,hd',hs⟩ := hr
  have hp := regular w hq he
  have hm' := hm
  rw [←field_eval,spec] at hm'
  have hγ : (chart p).field.trace m=tr p.make m := by rw [←spec,field_trace]
  have hr₀ : 0 < -(chart p).B*w.r := mul_pos (neg_pos.mpr hb) w.hr
  have ht' : w.params.field.trace (w.change.map m) ≠ 0 := by
    rw [w.trace,hγ];exact div_ne_zero ht hr₀.ne'
  have hy' : 0<(w.change.map m).2 := by rw [w.ordinate];exact div_pos hy w.hr
  rw [spec]
  apply Narrow.pull w.change
  by_contra hn'
  have hr := (ChamberInputs.one_double_multiple hp hq (strong w ha) hy' ht' hn').2
  have hv := ChamberInputs.Other.nonpos hp (w.change.equilibrium hm') hy'
    (by rcases hr with h|h;exacts [.inr h.2.1.le,.inl h.2.1.le])
  rw [w.trace,hγ,div_le_iff₀ hr₀,zero_mul] at hv
  have hg : 0<(1+2*p.q)*p.g := by
    change 0 < (1+2*(chart p).q)*(chart p).g
    rw [w.prod];exact mul_pos hr₀ (w.hr.trans w.hrs)
  have hD : 0<p.d := by
    change 0 < (chart p).d
    rw [w.sum];exact mul_pos (neg_pos.mpr hb) (add_pos w.hr (w.hr.trans w.hrs))
  have hx := Secant.partner ha hq hD hb hg hm hz hy hn hd hd' hv
  exact hs.not_ge (mul_nonpos_of_nonneg_of_nonpos hx.le hv)
end Both

namespace Strong
variable (h : Strong p)
include h

theorem uniform_west (hb : p.B < 0) (he : vel p.make m=0) (hy : 0<m.2)
    (ht : tr p.make m≠0) (hr : Uniform p.make m) : Narrow (field p.make) m := by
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
  exact Both.uniform w hb h.q h.log h.gap he hy ht hr hG₀ hH₀

theorem uniform_upper (he : vel p.make m=0) (hy : 0<m.2)
    (ht : tr p.make m≠0) (hr : Uniform p.make m) : Narrow (field p.make) m := by
  rcases lt_or_gt_of_ne h.mix with hb|hb
  · exact h.uniform_west hb he hy ht hr
  have u := map_right p
  have hr' : Uniform (-p.make) m := by simpa using hr.scale (by norm_num : (-1:ℝ) ≠ 0)
  have hx := hr'.push u
  rw [mx_formula] at hx
  have hm : vel (right p).make (X m)=0 := by
    rw [←mx_formula,u.forward,Node.neg_vel,he,neg_zero,act_zero]
  have ht' : tr (right p).make (X m)≠0 := by rw [right_trace];exact neg_ne_zero.mpr ht
  have hh := h.mirror.uniform_west (neg_neg_of_pos hb) hm hy ht' hx
  rw [←mx_formula] at hh
  apply Narrow.unscale (by norm_num : (-1:ℝ) ≠ 0)
  simpa only [neg_one_smul] using Narrow.unpush u hh

theorem uniform (he : vel p.make m=0)
    (ht : tr p.make m≠0) (hr : Uniform p.make m) : Narrow (field p.make) m := by
  rcases lt_trichotomy 0 m.2 with hy|hy|hy
  · exact h.uniform_upper he hy ht hr
  · have hh := congrArg Prod.snd he
    have hg : p.g=0 := by simpa [vel,hom,Raw.make,←hy] using hh
    exact h.narrow_line hg he ht
  have u := map_down p
  have hx := hr.push u
  rw [my_formula] at hx
  have hm : vel (down p).make (Y m)=0 := by rw [←my_formula,u.forward,he,act_zero]
  have ht' : tr (down p).make (Y m)≠0 := by rwa [down_trace]
  have hh := h.lower.uniform_upper hm (neg_pos.mpr hy) ht' hx
  rw [←my_formula] at hh
  exact Narrow.unpush u hh

end Strong
theorem rect_uniform {f : Coeff} (h : Chart.Rect f)
    (hq : f 3<0 ∨ 1<f 3) (ha : (f 4)^2 + 4*(1-f 3)*f 5<0)
    (hj : f 3≠ -1) (hp : 1+2*f 3≠0) (hb : f 4≠0)
    (he : vel f m=0) (ht : tr f m≠0) (hr : Uniform f m) : Narrow (field f) m := by
  have hv : Strong (Binest.raw f) := ⟨hq,ha,hj,hp,hb⟩
  have hk := hv.uniform (m:=m)
  rw [Binest.make_raw h] at hk
  exact hk he ht hr

end Chambers.Tests
