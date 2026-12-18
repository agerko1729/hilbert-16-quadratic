import AscendDuetLimit261

/-! Increase A to second order only. The linear displacement is
    then a pure change of pressure at a strong contact, or a
    detuning into the source sheet at zero trace. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles
open Bautin.Sky
variable {p : Params} {m : Plane} {R x : ℝ}

def advance (p : Params) (s t : ℝ) : Base := (p.A+t^2,p.e+s*t,p.j-t)
@[simp] theorem advance_zero (s : ℝ) : advance p s 0=base p := by simp [advance,base]

theorem amount (A : ℝ) : HasDerivAt (fun t : ℝ => A+t^2) 0 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).fun_pow 2).const_add A

theorem advance_deriv (p : Params) (s : ℝ) : HasDerivAt (advance p s) (0,s,-1) 0 := by
  have ht := hasDerivAt_id' (0:ℝ)
  unfold advance
  simpa only [mul_one] using (amount p.A).prodMk (((ht.const_mul s).const_add p.e).prodMk (ht.const_sub p.j))

theorem advance_cap (s : ℝ) : HasDerivAt (fun t => capH p (advance p s t)) (-1) 0 := by
  let g := fun a => capH p (a,p.e,p.j)
  have he : (fun t => capH p (advance p s t))=(fun t => g (p.A+t^2)-t) := by
    funext t
    simp only [g,capH,advance,res,fit,off,dip,Bautin.Sky.g,Params.k]
    ring
  have hd : Differentiable ℝ g := by
    simp only [g,capH,res,fit,off,dip,Bautin.Sky.g,Params.k];fun_prop
  rw [he]
  simpa only [Function.comp_apply,mul_zero,zero_sub] using
    ((hd _).hasDerivAt.comp 0 (amount p.A)).fun_sub (hasDerivAt_id' (0:ℝ))

theorem advance_height (s : ℝ) : HasDerivAt (fun t => height p (advance p s t)) (p.A*s-1) 0 := by
  have ht := hasDerivAt_id' (0:ℝ)
  have ha := amount p.A
  apply ((ht.const_sub p.j).sub ((ha.mul ((ha.const_mul p.C).add ((ht.const_mul s).const_add p.e))).const_sub
    ((1+p.q)*p.t^2))).congr_deriv
  simp;ring

theorem decrease_zero {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0) (hd : d<0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), f t<f 0 := by
  have ht := eventually_nhdsWithin_sign_eq_of_deriv_pos (f:=fun t => f 0-f t)
    (by rw [(hf.const_sub _).deriv];exact neg_pos.mpr hd) (sub_self _)
  filter_upwards [ht.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hg
  exact sub_pos.mp (sign_eq_one_iff.mp (ht.trans (sign_pos (sub_pos.mpr hg))))

theorem Horizon.heated (h : Horizon p m) (ht : 0<p.field.trace m) : 0<height p (base p) := by
  rw [Params.mark_trace h.toLargerSide.hp h.well.upper h.zero,Params.h,div_pos_iff_of_pos_right h.well.upper] at ht
  have ha := sub_pos.mp (pos_of_mul_pos_left ht (by linarith [h.well.upper]))
  rw [←height_eq h.toLargerSide.hp]
  exact (h.well.sign_R h.pos).1.mpr ha

def speed (p : Params) (m : Plane) := if p.field.trace m=0 then 2/p.A else 0
theorem Horizon.forward (h : Horizon p m) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), let v := advance p (speed p m) t
      p.A<v.1 ∧ capH p v≤0 ∧ 0<height p v := by
  let s := speed p m
  have hc := decrease_zero (advance_cap (p:=p) s) (by norm_num)
  have hv := advance_height (p:=p) s
  have hg : ∀ᶠ t in 𝓝[>] (0:ℝ),0<height p (advance p s t) := by
    rcases h.nonneg.eq_or_lt with he|he
    · have hd : -(p.A*s-1)<0 := by unfold s speed;rw [ite_eq_left he.symm];field_simp [h.pos.ne'];norm_num
      have hm := decrease_zero hv.fun_neg hd
      have h₀ : 0≤height p (advance p s 0) := by rw [advance_zero,←height_eq h.toLargerSide.hp];exact h.box.choose_spec.weak
      exact hm.mono fun _ hh => h₀.trans_lt (neg_lt_neg_iff.mp hh)
    exact (hv.continuousAt.eventually_mem (Ioi_mem_nhds (by rw [advance_zero];exact h.heated he))).filter_mono nhdsWithin_le_nhds
  filter_upwards [hc,hg,self_mem_nhdsWithin] with t hc hg ht
  rw [advance_zero] at hc
  exact ⟨lt_add_of_pos_right p.A (sq_pos_of_pos ht),hc.le.trans h.high,hg⟩

end Chambers.Ascend.Duets
