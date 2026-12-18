import AscendMixedWell261

/-! At a hyperbolic attracting return the inverse marked
return has positive displacement slope. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles Confinement
open One.Stable (Cross)
variable {p : Params} {m : Plane} {x y : ℝ}

theorem reverse_twice (F : Field) : F.reverse.reverse=F := by
  cases F
  simp [Field.reverse,Poly.negative]

theorem Well.back_zero (h : Well p m) : p.field.reverse.eval m=0 := by
  rw [Field.eval_reverse,h.zero,neg_zero]

theorem Well.back_hit (h : Well p m) (hx : 0<x) (hy : 0<y)
    (he : p.field.FirstHit (markRay m) (launch m y) (launch m x)) :
    HasRay p.field.reverse m x ∧ rayReturn p.field.reverse m x=y := by
  have hf := rayReturn_eq hx he
  have hr : HasRay p.field m y :=
    ⟨hy,hf.symm ▸ hx,by rw [h.launch_rate];exact (mul_pos hy h.upper).ne',
      by rw [hf,h.launch_rate];exact (mul_pos hx h.upper).ne',by rwa [hf]⟩
  have hh := hr.reverse
  rwa [hf] at hh

theorem Well.forward_fixed (h : Well p m) (hy : HasRay p.field.reverse m y)
    (he : rayReturn p.field.reverse m y=y) : Cross p m y := by
  have hf := hy.reverse
  rw [he,reverse_twice] at hf
  exact ⟨h.zero,h.upper,hf.1,hf.2⟩

theorem Well.back_slope (h : Well p m) (hy : HasRay p.field.reverse m y)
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

theorem Well.greater_back (h : Well p m) (hx : Cross p m x) (hxy : x<y)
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

end Chambers.Ascend
