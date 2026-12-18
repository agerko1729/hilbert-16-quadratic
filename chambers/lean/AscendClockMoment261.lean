/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import AscendClockVariation261
import AscendClockBound261

/-! Period estimate in the variation coordinates. -/
open Set Filter MeasureTheory FourCycles FourCycles.Variation
open scoped Topology
noncomputable section
namespace ChamberMixed
variable {p : Params}

private theorem dprim_local {p : Params} (L : Trajectory p) (s : ℝ) (ht : s∈Icc 0 L.T) :
    HasDerivAt (fun x => L.w x * primitive p (L.z x))
      (L.w s * derivative p (L.z s)) s := by
  have hx : HasDerivAt (fun x => (L.z x).1) (p.field.eval (L.z s)).1 s := by
    simpa using (L.solution s ht).hasFDerivAt.fst.hasDerivAt
  have hy : HasDerivAt (fun x => (L.z x).2) (p.field.eval (L.z s)).2 s := by
    simpa using (L.solution s ht).hasFDerivAt.snd.hasDerivAt
  have hr := ((((hy.div_const p.A).const_mul (-c p)).add_const (p.q*t p)).const_mul (v p))
  have hs := (((hx.const_mul (c p^2/(1+p.q))).add_const (2*(1-p.A))).const_mul
    (p.q^2*v p^2))
  have h := (L.weight s ht).mul (((hy.pow 2).add ((hr.add hs).const_mul (M p))).const_mul (factor p))
  convert! h using 1
  dsimp only [primitive,derivative,R,S,Z,Pi.add_apply,Pi.mul_apply,Pi.pow_apply]
  ring

theorem weighted_cut (h : Box p) (L : Trajectory p) (hn : L.w L.T=1) :
    p.q^2*ChamberClock.mass 1 L<p.A*L.numerator := by
  let F := fun t => L.w t*derivative p (L.z t)
  let N := fun t => p.A*(L.w t*L.y t*(1+L.y t))-p.q^2*(L.w t*L.y t^(1:ℝ)*L.Q t)
  have hc : ContinuousOn F (Icc 0 L.T) := by
    intro t ht
    have hz := (L.solution t ht).continuousAt
    have hw := (L.weight t ht).continuousAt
    apply ContinuousAt.continuousWithinAt
    unfold F derivative R S Z Field.eval Field.trace Poly.eval Poly.dx Poly.dy
    fun_prop
  have hF := hc.intervalIntegrable_of_Icc (μ:=volume) L.pos.le
  have h₀ := (L.continuous_num.intervalIntegrable_of_Icc (μ:=volume) L.pos.le).const_mul p.A
  have h₁ := ((ChamberClock.mass_cont L 1).intervalIntegrable_of_Icc (μ:=volume) L.pos.le).const_mul (p.q^2)
  have hpos (t : ℝ) (ht : t∈Icc 0 L.T) : 0<N t-F t := by
    have he := mul_lt_mul_of_pos_left (lower h _ (L.upper _ ht).le) (L.positive _ ht)
    unfold N F Trajectory.y Trajectory.Q
    rw [Real.rpow_one]
    unfold desired at he
    linarith only [he]
  have hN : ContinuousOn N (Icc 0 L.T) :=
    (continuousOn_const.mul L.continuous_num).sub (continuousOn_const.mul (ChamberClock.mass_cont L 1))
  have hr := intervalIntegral.integral_pos L.pos (hN.sub hc)
    (fun t ht => (hpos t (Ioc_subset_Icc_self ht)).le) ⟨0,⟨le_rfl,L.pos.le⟩,hpos _ ⟨le_rfl,L.pos.le⟩⟩
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t hh => dprim_local L t (by rwa [uIcc_of_le L.pos.le] at hh)) hF
  rw [hn,L.closed,L.start,sub_self] at ht
  change 0<∫ t in 0..L.T,N t-F t at hr
  rw [intervalIntegral.integral_sub (show IntervalIntegrable N volume 0 L.T from h₀.sub h₁) hF,ht,sub_zero] at hr
  unfold N at hr
  rw [intervalIntegral.integral_sub h₀ h₁,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hr
  exact sub_pos.mp hr

theorem moment_cut (h : Box p) (v : Trajectory (shift p 0)) (hn : v.w v.T=1)
    (hv : 0<ChamberClock.moment 1 v) : p.q^2/p.A<ChamberClock.moment 1 v := by
  have h₀ := weighted_cut (p:=shift p 0) (by simpa) v hn
  change p.q^2*ChamberClock.mass 1 v<p.A*v.numerator at h₀
  have hN : 0<v.numerator := by
    have hd (t : ℝ) (ht : t∈Icc 0 v.T) : 0<v.w t*v.y t*(1+v.y t) := by
      have := v.positive t ht
      have hy : 0<v.y t := v.upper t ht
      positivity
    exact intervalIntegral.integral_pos v.pos v.continuous_num
      (fun t ht => (hd t (Ioc_subset_Icc_self ht)).le) ⟨0,⟨le_rfl,v.pos.le⟩,hd _ ⟨le_rfl,v.pos.le⟩⟩
  have hm := (div_pos_iff_of_pos_left hN).mp hv
  exact (div_lt_div_iff₀ h.pos hm).mpr (by linarith only [h₀])

end ChamberMixed