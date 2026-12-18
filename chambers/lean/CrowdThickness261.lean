import CrowdSaddleTrace261
/-! A double trap forces a positive saddle trace in
the time direction of its strong source. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Offset (Raw)
open FourCycles (DoubleParams)
open FourCycles.Perko.Chart (BothRoots)
open Tests (chart Narrow At)
open Chambers.Affine
variable {p : Raw} {w : Binest.Data} {t : ℝ} {m s : Plane} {f : Coeff}

theorem Roots.sign_saddle (h : Roots w) (ho : Oval (w.chart t)) (ht : t<0)
    (hx : 0≤tr (w.F t) w.x) (a : BothRoots (chart (w.chart t))) : a.params.U≤0 := by
  have hz := h.poles t
  have h₁ := (trace_range a hz.2.2.1 h.sides.2.2.1 ht).mp hx
  have hv : w.y.2<w.x.2 := by
    have hk := one_div_lt_one_div_of_lt h.X h.xy
    simpa [Binest.Data.x,Binest.Data.y,Chart.pt,div_neg,neg_div] using hk
  have he : w.y.2≤a.r := by
    by_contra! hh
    exact (h.node ho).1.not_ge ((trace_range a hz.2.2.2 h.sides.2.2.2 ht).mpr ⟨hh.le,hv.le.trans h₁.2⟩)
  have hn : a.params.R 1≤0 := by
    rw [first_force]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (h.force_between a.hr he h₁.1)
  exact div_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr ((one_lt_div a.hr).mpr a.hrs).le)

theorem narrow_one (ho : Oval p) (hs : SimpleZeros p.make) (h₁ : p.g=1)
    (ha : At p.make m) (hy : 0<m.2) (hz : vel p.make s=0) (hd : det p.make s<0)
    (hu : 0<s.2) (hb : p.B<0) (hm : tr p.make m<0) (ht : 0≤tr p.make s) : Narrow (field p.make) m := by
  obtain ⟨w,h,he,rfl,rfl⟩ := formula_one ho hs h₁ ha hy hz hd hu
  let t := p.B
  change w.chart t=p at he
  rw [←he] at ho ha ht hm ⊢
  have k : Wing (w.chart t) w.a := ⟨ho,hb,hy,by rw [←Tests.spec,field_eval];exact ha.zero,
    by rwa [←Tests.spec,field_trace],carries_iff.mpr (ha.showUp.resolve_left (fun he=>hm.ne ((field_trace _ _).symm.trans he)))⟩
  obtain ⟨a⟩ := k.roots
  rw [Tests.spec]
  apply Narrow.pull a.change
  exact DoubleParams.high_unique (k.regular a) h.lo h.hi (k.short a).le (h.sign_saddle ho hb ht a) (k.beyond a)

theorem raw_narrow (ho : Oval p) (hs : SimpleZeros p.make)
    (ha : At p.make m) (hy : 0<m.2) (hz : vel p.make s=0) (hd : det p.make s<0)
    (hu : 0<s.2) (hb : p.B<0) (hm : tr p.make m<0) (ht : 0≤tr p.make s) : Narrow (field p.make) m := by
  obtain ⟨M,hM,k,he⟩ := unit_frame ho
  apply Narrow.unpush k
  have h₁ : vel (unit p).make (short p s)=0 := by rw [←he,k.forward,hz,act_zero]
  have h₂ : det (unit p).make (short p s)<0 := by rw [←he,(k.eigenvalues s).2];exact hd
  have h₃ : 0<(act M m+0).2 := by rw [he];exact div_pos hy ho.offset
  apply narrow_one (unit_oval ho) (Wheel.simple_push k hs) rfl (ha.push k) h₃ h₁ h₂ (div_pos hu ho.offset)
    (mul_neg_of_neg_of_pos hb ho.offset) ((k.eigenvalues _).1.trans_lt hm)
  rwa [←he,(k.eigenvalues _).1]

theorem Model.reverse_thin (h : Model p) (hs : SimpleZeros p.make)
    (hg : p.g<0) (hb : 0<p.B) (ha : At p.make m) (hy : 0<m.2)
    (hz : vel p.make s=0) (hd : det p.make s<0) (hu : 0<s.2)
    (hm : 0<tr p.make m) (ht : tr p.make s≤0) : Narrow (field p.make) m := by
  have k := Tests.map_right p
  apply Narrow.unscale (by norm_num : (-1:ℝ)≠0)
  rw [neg_one_smul]
  apply Narrow.unpush k
  rw [Tests.mx_formula]
  apply raw_narrow (h.mirror.oval (neg_pos.mpr hg)) (Wheel.simple_push k (Wheel.simple_rev hs)) ha.mirror hy
    (s:=Tests.X s) _ _ hu (neg_neg_of_pos hb) (by rw [Tests.right_trace];exact neg_neg_of_pos hm)
    (by rw [Tests.right_trace];exact neg_nonneg.mpr ht)
  · rw [←Tests.mx_formula,k.forward,Node.neg_vel,hz,neg_zero,act_zero]
  rwa [Tests.right_det]

theorem Doubled.positive_of {A : Matrix2} {u : Plane} (h : Doubled f) (a : Pushes A u f p.make)
    (hA : 0<determinant A) (ho : Model p) (hz : vel f s=0) (hd : Chambers.det f s<0) : 0<tr f s := by
  by_contra! hh
  obtain ⟨hg,hb⟩ := h.chart a hA
  have hv := h.at_mark.push a
  have hy := rotor_high a hA h.rotor
  have ht := h.trace.trans_eq (a.eigenvalues 0).1.symm
  have hs := Wheel.simple_push a h.simple
  have hf := h.full.push a
  let z := act A s+u
  have he : vel p.make z=0 := by rw [a.forward,hz,act_zero]
  have hu : Chambers.det p.make z<0 := (a.eigenvalues s).2.trans_lt hd
  have hk : 0<z.2 := by
    rcases lt_trichotomy z.2 0 with hh|hh|hh
    · exact (hg.not_gt (ho.forward hs hf hb.ne' hv hy ht he hu hh)).elim
    · have hw := (rectangular _).xy he
      change z.1*z.2= -p.g at hw
      rw [hh,mul_zero] at hw;linarith only [hw,hg]
    exact hh

  exact h.pair.crowded h.rotor.base (h.data.2.1 h.trace.ne' h.pair.forced) (Narrow.unpush a
    (ho.reverse_thin hs hg hb hv hy he hu hk ht ((a.eigenvalues s).1.trans_le hh)))

theorem Doubled.positive (h : Doubled f) (hz : vel f s=0) (hd : Chambers.det f s<0) : 0<tr f s := by
  obtain ⟨a,b,ht,hk⟩ := Node.has_Q (Node.Elliptic.delta_negative h.inf h.unique)
  have hv : TurnBase f a b := ⟨h.inf,h.lead,h.unique,ht,hk⟩
  exact h.positive_of hv.push hv.direct hv.model hz hd
end Chambers.Fence.Crowd
