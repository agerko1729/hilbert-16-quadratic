import SctGerm261

/-! A second exceptional polynomial for the larger
    oblique direction. Its vanishing can be avoided
    by a proportionally small radial tilt. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Bridge
open Node.Elliptic (key same_lead line horizontal_tilt)
open Wheel (tilt tilt_cont)
variable {f g : Coeff}

def larger (f : Coeff) := f 5*(f 10-2*f 3)^2-(f 10-2*f 3)*f 4*f 11-f 3*(f 4)^2
def dual (f : Coeff) := key f*larger f

theorem dual_same (h : Unfold.same f g) : dual f=dual g := by
  obtain ⟨hu,hv,hh,_,hk,ht⟩ := same_lead h
  simp only [dual,key,larger,hu,hv,hh,hk,ht]

theorem dual_finite {u : ℝ} (h : dual (line f g u)≠0) : {t | dual (line f g t)=0}.Finite := by
  let r := fun i : Fin 12 => (1-Polynomial.X)*Polynomial.C (f i)+Polynomial.X*Polynomial.C (g i)
  let q := r 10*(r 10+r 3)*(r 10+2*r 3)*(r 4*r 10+r 11*(r 10-2*r 3))*
    (r 5*(r 10-2*r 3)^2-(r 10-2*r 3)*r 4*r 11-r 3*(r 4)^2)
  have he (t : ℝ) : dual (line f g t)=q.eval t := by
    simp [q,r,dual,key,larger,line,mul_comm t]
  by_contra hn
  have hh : {t : ℝ | q.eval t=(0:Polynomial ℝ).eval t}.Infinite := by
    simpa only [he,Polynomial.eval_zero,Set.Infinite] using hn
  rw [he,Polynomial.eq_of_infinite_eval_eq _ _ hh,Polynomial.eval_zero] at h
  exact h rfl

theorem avoid_larger (hf : f 5≠0) (p : Plane) : ∃ᶠ v in 𝓝 p, larger (tilt f v)≠0 := by
  intro hn
  let V := fun t : ℝ => (p.1+t,p.2)
  have hc : Continuous V := by unfold V;fun_prop
  have he : V 0=p := by simp [V]
  have h : ∀ᶠ t in 𝓝 (0:ℝ), larger (tilt f (V t))=0 := by
    simpa only [not_not] using ((show Tendsto V (𝓝 0) (𝓝 p) from he ▸ hc.tendsto 0).eventually hn)
  have hp := h.self_of_nhds
  have hh : ∀ᶠ t in 𝓝 (0:ℝ),larger (tilt f (V (-t)))=0 := by
    have he : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg : Continuous (fun t : ℝ=> -t)).tendsto 0
    exact he.eventually h
  obtain ⟨t,ht,h₁,h₂⟩ := ((eventually_mem_nhdsWithin (s:=Ioi 0)).and ((h.and hh).filter_mono nhdsWithin_le_nhds)).exists
  apply mul_ne_zero hf (pow_ne_zero 2 (show 0<t from ht).ne')
  simp [larger,tilt,V] at hp h₁ h₂
  linear_combination (h₁+h₂)/2-hp

theorem dual_tilt (h : f 9=0) (hi : ¬badInfinity f) (hf : f 5≠0) :
    ∃ᶠ v in 𝓝 (0:Plane), dual (tilt f v)≠0 := by
  intro hn
  obtain ⟨v,hk,hh⟩ := ((horizontal_tilt h hi).and_eventually (eventually_eventually_nhds.mpr hn)).exists
  have hc : Continuous (fun v => key (tilt f v)) := (by unfold key;fun_prop : Continuous key).comp (tilt_cont f)
  obtain ⟨u,hu,he,hh⟩ := ((avoid_larger hf v).and_eventually ((hc.continuousAt.eventually_ne hk).and hh)).exists
  exact hh (mul_ne_zero he hu)

end Chambers.Sct.Bridge
