import CrowdCut261
import SpokeEnd261
import SctSaddle261

/-! No period limit can contain an entire equatorial arc.
The two endpoints would straddle the same persistent cut. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Limit (limitOrbit)
variable {ι : Type*} {l : Ultrafilter ι} {f : Coeff} {F : ι→Coeff} {T : ι→ℝ} {x : ℝ→Space}
variable {p v : Plane}
namespace Cut
variable (h : Cut f p v)
include h
theorem no_return {K s t : ℝ} (hx : ClosedOrbit f x K) (hs : 0<Network.line p v (x s))
    (ht : Network.line p v (x t)<0) : False := by
  have he (n : ℕ) : x (t+n*K)=x t := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,←add_assoc,hx.periodic,ih]
  obtain ⟨n,hn⟩ := exists_nat_gt ((s-t)/K)
  have hk : s<t+n*K := by linarith only [(div_lt_iff₀ hx.pos).mp hn]
  have hm := Network.line_rate hx.toTrajectory p v
  have hu : 0<Network.line p v (x (t+n*K)) := by
    apply FourCycles.Excursion.upcross (f:=Network.line p v ∘ x) hk (fun y _ => (hm y).differentiableAt) _ hs.le
    intro y _ hy
    change Network.line p v (x y)=0 at hy
    rw [(hm y).deriv,hy,mul_zero,sub_zero]
    exact h.edge (hx.interior _) hy
  rw [he] at hu
  exact ht.not_gt hu

theorem same_side (hf : Tendsto F l (𝓝 f)) (hx : limitOrbit l F T x) {s t : ℝ}
    (hs : 0<Network.line p v (x s)) (ht : Network.line p v (x t)<0) : False := by
  obtain ⟨z,hz,he⟩ := hx
  have hc : Continuous (Network.line p v) := by unfold Network.line wedge;fun_prop
  have h₁ := ((hc.tendsto _).comp (he s)).eventually (Ioi_mem_nhds hs)
  have h₂ := ((hc.tendsto _).comp (he t)).eventually (Iio_mem_nhds ht)
  obtain ⟨n,hg,hz,h₁,h₂⟩ := ((hf.eventually h.persists).and (hz.and (h₁.and h₂))).exists
  exact hg.no_return hz h₁ h₂
end Cut

theorem no_polar_arc (hi : ¬badInfinity f) (ha : angularTag f=1)
    (hc : Cut f p v) (hf : Tendsto F l (𝓝 f)) (hx : limitOrbit l F T x)
    {q r : Space} (e : Arc f q r x) (hq : saddle f q) (hr : saddle f r) (t : ℝ) : (x t).2≠0 := by
  intro he
  have h (s : ℝ) : (x s).2=0 := by
    have hh := e.orbit.height t s
    rw [he,zero_mul] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_right (Real.exp_ne_zero _)
  obtain ⟨q,u⟩ := q
  obtain ⟨r,w⟩ := r
  have hh : (Prod.snd ∘ x) = fun _ => (0:ℝ) := funext h
  have hu : u=0 := tendsto_nhds_unique
    (continuous_snd.continuousAt.tendsto.comp e.start) (by rw [hh];exact tendsto_const_nhds)
  have hw : w=0 := tendsto_nhds_unique
    (continuous_snd.continuousAt.tendsto.comp e.stop) (by rw [hh];exact tendsto_const_nhds)
  subst u;subst w
  obtain ⟨h₁,hn,h₂,_⟩ := Equator.data hq
  obtain ⟨h₃,_,h₄,_⟩ := Equator.data hr
  rcases Equator.antipodal h₁ h₃ (Equator.radial_unique hi ha h₂ h₄) with hq|hq
  · subst r;exact Equator.cannot_return e h
  subst r
  have hl : wedge v q≠0 := by
    intro he
    have he' : wedge q v=0 := by unfold wedge at *;linarith only [he]
    obtain ⟨a,he⟩ := Equator.proportional hn he'
    apply hc.1.ne'
    rw [he,show ang f (a • q)=a^3*ang f q by simp [ang,hom];ring,h₂,mul_zero]
  have hk : Continuous (Network.line p v) := by unfold Network.line wedge;fun_prop
  have h₁ := hk.continuousAt.tendsto.comp e.start
  have h₂ := hk.continuousAt.tendsto.comp e.stop
  rw [show Network.line p v (q,0)=wedge v q by simp [Network.line]] at h₁
  rw [show Network.line p v (-q,0)= -wedge v q by simp [Network.line,wedge];ring] at h₂
  rcases lt_or_gt_of_ne hl with hl|hl
  · obtain ⟨s,hs⟩ := (h₁.eventually (Iio_mem_nhds hl)).exists
    obtain ⟨t,ht⟩ := (h₂.eventually (Ioi_mem_nhds (neg_pos.mpr hl))).exists
    exact hc.same_side hf hx ht hs
  obtain ⟨s,hs⟩ := (h₁.eventually (Ioi_mem_nhds hl)).exists
  obtain ⟨t,ht⟩ := (h₂.eventually (Iio_mem_nhds (neg_neg_of_pos hl))).exists
  exact hc.same_side hf hx hs ht
end Chambers.Fence.Crowd
