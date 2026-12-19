import AscendDuneHarbor261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open FourCycles Confinement
open Bautin (model)
open Bautin.Sky (Flight)
variable {p : Params} {m : Plane} {y : ℝ}

structure Bay (p : Params) (m : Plane) : Prop where
  region : Sun p
  upper : 0<m.2
  zero : p.field.eval m=0
  positive : 0<p.field.det m
  unique : ∀ b, 0<b.2 → p.field.eval b=0 → b=m

namespace Bay
variable (h : Bay p m)
include h

theorem unique_R (hy : 0<y) (he : p.R y=0) : y=m.2 := by
  have hf : p.field.eval (p.xNull y,y)=0 := by rw [p.field_nullcline hy.ne',he];rfl
  exact congrArg Prod.snd (h.unique _ hy hf)
theorem sign_R (hy : 0<y) : (0<p.R y ↔ y<m.2) ∧ (p.R y<0 ↔ m.2<y) := by
  obtain ⟨_,_,he,hd,_⟩ := station h.region h.zero
  have hr := h.positive
  rw [hd] at hr
  have hs := neg_of_mul_pos_right hr (neg_nonpos.mpr h.upper.le)
  have hv := eventually_nhdsWithin_sign_eq_of_deriv_pos (f:=fun y => -p.R y)
    (by rw [(slope_deriv p h.upper.ne').fun_neg.deriv];exact neg_pos.mpr hs) (by simp [he])
  have hc : ContinuousOn p.R (Ioi 0) := fun x hx => (slope_deriv p (ne_of_gt hx)).continuousAt.continuousWithinAt
  rcases lt_trichotomy y m.2 with h₁|rfl|h₁
  · have hp : 0<p.R y := by
      obtain ⟨v,hm,ht⟩ := ((show ∀ᶠ v in 𝓝[<] m.2,v∈Ioo y m.2 from Ioo_mem_nhdsLT h₁).and
        (hv.filter_mono nhdsWithin_le_nhds)).exists
      have hu := neg_neg_iff_pos.mp (sign_eq_neg_one_iff.mp (ht.trans (sign_neg (sub_neg.mpr hm.2))))
      by_contra! hn
      obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc hm.1.le (hc.mono (fun _ h => hy.trans_le h.1)) ⟨hn,hu.le⟩
      exact (hz.2.trans_lt hm.2).ne (h.unique_R (hy.trans_le hz.1) hz')
    exact ⟨iff_of_true hp h₁,iff_of_false hp.not_gt h₁.not_gt⟩
  · simp [he]
  have hp : p.R y<0 := by
    obtain ⟨v,hm,ht⟩ := ((show ∀ᶠ v in 𝓝[>] m.2,v∈Ioo m.2 y from Ioo_mem_nhdsGT h₁).and
      (hv.filter_mono nhdsWithin_le_nhds)).exists
    have hu := neg_pos.mp (sign_eq_one_iff.mp (ht.trans (sign_pos (sub_pos.mpr hm.1))))
    by_contra! hn
    obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc hm.2.le
      (hc.mono (fun _ hh => (h.upper.trans hm.1).trans_le hh.1)) ⟨hu.le,hn⟩
    exact (hm.1.trans_le hz.1).ne' (h.unique_R ((h.upper.trans hm.1).trans_le hz.1) hz')
  exact ⟨iff_of_false hp.not_gt h₁.not_gt,iff_of_true hp h₁⟩

theorem launch_rate (x : ℝ) : (p.field.eval (launch m x)).2=x*m.2 := by
  have he := congrArg Prod.snd h.zero
  rw [evalu,normal_eq] at he ⊢
  simp [launch] at *
  linarith only [he]

end Bay
theorem Sun.bay (h:Sun p) (hf:Bautin.Sky.Pure (model p)) (hy:0<m.2) (he:p.field.eval m=0) : Bay p m :=
  ⟨h,hy,he,(determinant ..).trans_gt (hf _ ((evalu ..).symm.trans he)),fun _ hv h₀=>h.upper_eq hf hy he hv h₀⟩
open One.Stable (Cross)
variable {x:ℝ}
theorem Bay.back_zero (h : Bay p m) : p.field.reverse.eval m=0 := by
  rw [Field.eval_reverse,h.zero,neg_zero]

theorem Bay.back_hit (h : Bay p m) (hx : 0<x) (hy : 0<y)
    (he : p.field.FirstHit (markRay m) (launch m y) (launch m x)) :
    HasRay p.field.reverse m x ∧ rayReturn p.field.reverse m x=y := by
  have hf := rayReturn_eq hx he
  have hr : HasRay p.field m y :=
    ⟨hy,hf.symm ▸ hx,by rw [h.launch_rate];exact (mul_pos hy h.upper).ne',
      by rw [hf,h.launch_rate];exact (mul_pos hx h.upper).ne',by rwa [hf]⟩
  have hh := hr.reverse
  rwa [hf] at hh

theorem Bay.forward_fixed (h : Bay p m) (hy : HasRay p.field.reverse m y)
    (he : rayReturn p.field.reverse m y=y) : Cross p m y := by
  have hf := hy.reverse
  rw [he,reverse_twice] at hf
  exact ⟨h.zero,h.upper,hf.1,hf.2⟩

theorem Bay.back_slope (h : Bay p m) (hy : HasRay p.field.reverse m y)
    (he : rayReturn p.field.reverse m y=y) (hd : deriv (Confinement.delta p.field m) y<0) :
    0<deriv (Confinement.delta p.field.reverse m) y := by
  let F := p.field
  let D := rayReturn F m
  let H := rayReturn F.reverse m
  have hh := h.forward_fixed hy he
  have hD := (hh.ray.regular h.zero).1.differentiableAt.hasDerivAt
  have hH := (hy.regular h.back_zero).1.differentiableAt.hasDerivAt
  have h₀ : D y=y := hh.fix
  have hsmall : H ∘ D =ᶠ[𝓝 y] id := by
    filter_upwards [(hh.ray.regular h.zero).2,Ioi_mem_nhds hy.pos] with z hz hp
    exact rayReturn_eq hp (reverse_hit hz.2)
  have hcomp : HasDerivAt (H ∘ D) (deriv H y*deriv D y) y := by
    have hc : HasDerivAt H (deriv H y) (D y) := by rwa [h₀]
    exact hc.comp y hD
  have hm : deriv H y*deriv D y=1 := hcomp.unique
    ((hasDerivAt_id y).congr_of_eventuallyEq hsmall)
  rw [delta_eq hh.ray h.zero,sub_neg] at hd
  rw [delta_eq hy h.back_zero,sub_pos]
  obtain ⟨G,_,hG⟩ := hh.ray.orbit h.zero hh.fix
  change deriv D y<1 at hd
  have hp : 0<deriv D y := hG.deriv_pos
  change 1<deriv H y
  by_contra! hu
  linarith only [hm,hd,mul_le_mul_of_nonneg_right hu hp.le]

theorem Bay.greater_back (h : Bay p m) (hx : Cross p m x) (hxy : x<y)
    (hr : ∀ r∈Icc x y, HasRay p.field.reverse m r)
    (hd : ∀ r∈Icc x y, Cross p m r → deriv (Confinement.delta p.field m) r<0) :
    y<rayReturn p.field.reverse m y := by
  have h₀ : rayReturn p.field.reverse m x=x := (h.back_hit hx.ray.pos hx.ray.pos hx.hit).2
  apply sub_pos.mp
  apply Excursion.upcross (f:=Confinement.delta p.field.reverse m) hxy
    (fun t ht => ((hr t ht).regular h.back_zero).1.differentiableAt.sub differentiableAt_id)
  · intro t ht he
    have hfix := sub_eq_zero.mp he
    exact h.back_slope (hr t ht) hfix (hd t ht (h.forward_fixed (hr t ht) hfix))
  exact sub_nonneg.mpr h₀.ge

end Chambers.Ascend.Dune
