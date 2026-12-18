import Extreme261
import PivotRound261

/-! A smooth weighted field on the closed projective half-plane.
Zero divergence on the two exceptional levels is harmless, since
a turn cannot stay on the level of its pivot. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Extreme
open FourCycles (wedge)
variable {p : Params} {z : ℝ → Space} {m : Plane} {l t : ℝ}

structure Bound (p : Params) (m : Plane) (l : ℝ) : Prop where
  below : m.2 < 0
  sign : ∀ x, 0 ≤ x → T p x + l*x*R p x ≤ 0
  strict : ∀ x, 0 < x → x ≠ (chart (m,1)).2 → T p x + l*x*R p x < 0

def energy (p : Params) (m : Plane) (l : ℝ) (z : Space) :=
  Network.sense (form p) m * Flux.flux (force p l) (chart (m,1)) (chart z - chart (m,1))

theorem segment (p : Params) (l : ℝ) (a b : Plane) : Flux.smooth (force p l) a b :=
  fun _ _ => (smooth p l).contDiffAt

theorem energy_cont {q : Space} (h : q.1.2 ≠ 0) : ContinuousAt (energy p m l) q :=
  continuousAt_const.mul ((segment _ _ _ _).cont.comp (f:=fun u => chart u - chart (m,1))
    ((chart_cont h).sub continuousAt_const))

theorem Bound.mean (h : Bound p m l) (v : Plane) (hv : 0 ≤ v.2) :
    let a := chart (m,1)
    0 ≤ Flux.mean (force p l) a (v-a) ∧
      (v.2 ≠ a.2 → 0 < Flux.mean (force p l) a (v-a)) := by
  let a := chart (m,1)
  have ha : 0 < a.2 := div_pos zero_lt_one (neg_pos.mpr h.below)
  have he (s : ℝ) : (Flux.ray a (v-a) s).2 = (1-s)*a.2+s*v.2 := by simp [Flux.ray]; ring
  have hnon (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      0 ≤ s * Flux.div (force p l) (Flux.ray a (v-a) s) := by
    have ho : 0 ≤ (Flux.ray a (v-a) s).2 := by
      rw [he]; exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) ha.le) (mul_nonneg hs.1 hv)
    rw [divergence]
    exact mul_nonneg hs.1 (mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ho) (Real.exp_pos _).le) (h.sign _ ho))
  refine ⟨intervalIntegral.integral_nonneg zero_le_one hnon,fun hn => ?_⟩
  apply intervalIntegral.integral_pos zero_lt_one (segment _ _ _ _).div (fun s hs => hnon s ⟨hs.1.le,hs.2⟩)
  refine ⟨1/2,by norm_num,?_⟩
  have hh := he (1/2)
  have hpos : 0 < (Flux.ray a (v-a) (1/2)).2 := by linarith
  have hne : (Flux.ray a (v-a) (1/2)).2 ≠ a.2 := by
    intro hx; apply hn; change v.2 = a.2; linarith
  rw [divergence]
  exact mul_pos (by norm_num) (mul_pos_of_neg_of_neg
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hpos) (Real.exp_pos _)) (h.strict _ hpos hne))

theorem Bound.grows (h : Bound p m l) (hz : Trajectory (form p) z)
    (hb : ∀ t, (z t).1.2 < 0)
    (ha : ∀ t, 0 < Network.sense (form p) m*wedge (Sense.vector m (z t)) (hom (form p) (z t).1 (z t).2)) :
    StrictMono (energy p m l ∘ z) := by
  let a := chart (m,1)
  let u := chart ∘ z
  let v := fun t => -(z t).1.2 • G p (u t)
  let e := Network.sense (form p) m
  let d := fun t => Flux.mean (force p l) a (u t - a)
  let H := energy p m l ∘ z
  have hu (t) : HasDerivAt u (v t) t := rate hz (hb t).ne
  have hc (t) : 0 < e * wedge (u t - a) (v t) := by
    dsimp only [u,v,a,comp_apply]
    rw [orient h.below.ne (hb t).ne,←mul_div_assoc]
    exact div_pos (ha t) (mul_pos (sq_pos_of_ne_zero (hb t).ne) (neg_pos.mpr h.below))
  have hd (t) : 0 ≤ d t ∧ ((u t).2 ≠ a.2 → 0 < d t) :=
    h.mean _ (div_nonneg (hz.mem t).2 (neg_nonneg.mpr (hb t).le))
  have hr (t) : HasDerivAt H (e * wedge (u t - a) (v t) * d t) t := by
    have hx : wedge (v t) (force p l (u t)) = 0 := by simp [v,wedge,force]; ring
    rw [mul_assoc]
    exact (Flux.rate (hu t) (segment _ _ _ _) hx).const_mul _
  have hm : Monotone H := monotone_of_deriv_nonneg (fun t => (hr t).differentiableAt)
    (fun t => (hr t).deriv.symm ▸ mul_nonneg (hc t).le (hd t).1)
  intro r s hrs
  change H r < H s
  apply (hm hrs.le).lt_of_ne
  intro he
  have hv (t) (ht : t ∈ Ioo r s) : (u t).2 = a.2 := by
    have hh : H =ᶠ[𝓝 t] fun _ => H r := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with w hw
      exact le_antisymm ((hm hw.2.le).trans_eq he.symm) (hm hw.1.le)
    have he' := hh.deriv_eq
    rw [(hr t).deriv,deriv_const] at he'
    by_contra hn
    exact (mul_pos (hc t) ((hd t).2 hn)).ne' he'
  obtain ⟨t,ht,ht'⟩ := exists_between hrs
  have hq : (fun t => (u t).2) =ᶠ[𝓝 t] fun _ => a.2 :=
    eventually_of_mem (isOpen_Ioo.mem_nhds ⟨ht,ht'⟩) hv
  have he' := hq.deriv_eq
  have h' : HasDerivAt (fun t => (u t).2) (v t).2 t := (hu t).snd
  rw [h'.deriv,deriv_const] at he'
  have hh := hc t
  simp [wedge,hv t ⟨ht,ht'⟩,he'] at hh

end Chambers.Extreme
