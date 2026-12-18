import CrowdLobe261
/-! A transverse cut through the neighborhood of a finite
saddle persists under perturbations of all coefficients. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Collar (rotation)
variable {f : Coeff} {s p v : Plane}
def measureCut (f : Coeff) (p v : Plane) := 4*ang f v*wedge v (vel f p)-(rotation f p v)^2
def Cut (f : Coeff) (p v : Plane) := 0<ang f v ∧ 0<measureCut f p v

theorem transverse (hi : ¬badInfinity f) (ha : angularTag f=1) (hd : det f s<0) :
    ∃v,rotation f s v=0 ∧ 0<ang f v := by
  obtain ⟨u,v,he,h₁,h₂,_⟩ := Axes.pair_zero (f:=f) (p:=s) (by linarith only [hd,sq_nonneg (tr f s)])
  have hu : ∃v,rotation f s v=0 ∧ ang f v≠0 := by
    by_cases h : ang f u=0
    · exact ⟨v,h₂,fun h'=>he (Equator.radial_unique hi ha h h')⟩
    exact ⟨u,h₁,h⟩
  obtain ⟨v,hv,h⟩ := hu
  rcases lt_or_gt_of_ne h with h|h
  · refine ⟨-v,?_,?_⟩
    · simp only [rotation,wedge,act,Prod.fst_neg,Prod.snd_neg] at hv ⊢
      linear_combination hv
    rw [show ang f (-v)= -ang f v by simp [ang,hom];ring]
    exact neg_pos.mpr h
  exact ⟨v,hv,h⟩

theorem cut_near (hi : ¬badInfinity f) (ha : angularTag f=1) (hz : vel f s=0) (hd : det f s<0) :
    ∃p v,Cut f p v := by
  obtain ⟨v,hv,ht⟩ := transverse hi ha hd
  have hh : v≠0 := by intro he;simp [ang,he] at ht
  let u := act (inv (jac f s)) (-v.2,v.1)
  have hu : act (jac f s) u=(-v.2,v.1) := act_inv _ _ (by rw [determinant_jac];exact hd.ne)
  let a := wedge v (act (jac f s) u)
  have ha : 0<a := by
    rw [show a=Affine.sq v by unfold a;rw [hu];unfold wedge Affine.sq;ring]
    exact Affine.sq_pos hh
  let R := fun t : ℝ=>4*ang f v*(a+t*wedge v (hom f u 0))-t*(rotation f (s+u) v)^2
  have hc : Continuous R := by unfold R;fun_prop
  have hr : 0<R 0 := by simp [R];positivity
  have hp := (hc.continuousAt.eventually_const_lt hr).filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))
  obtain ⟨t,ht',hu⟩ := (eventually_mem_nhdsWithin.and hp).exists
  refine ⟨s+t • u,v,ht,?_⟩
  have he : rotation f (s+t • u) v=t*rotation f (s+u) v := by
    simp [rotation,wedge,act,jac] at hv ⊢
    linear_combination (1-t)*hv
  rw [show measureCut f (s+t • u) v=t*R t by
    rw [measureCut,Axes.quadratic_ray hz,he];simp [R,a,wedge];ring]
  exact mul_pos ht' hu

namespace Cut
variable (h : Cut f p v)
include h
theorem persists : ∀ᶠ g in 𝓝 f,Cut g p v := by
  have hc : Continuous (fun g=>ang g v) := by unfold ang hom;fun_prop
  have hs : Continuous (fun g=>measureCut g p v) := by unfold measureCut ang rotation vel hom jac act wedge;fun_prop
  exact (hc.continuousAt.eventually_const_lt h.1).and (hs.continuousAt.eventually_const_lt h.2)

theorem ne : v≠0 := by intro he;have hh:=h.1;simp [ang,he] at hh
theorem edge {z : Space} (hz : 0<z.2) (he : Network.line p v z=0) : 0<wedge v (hom f z.1 z.2) := by
  obtain ⟨t,ht⟩ := Equator.proportional h.ne he
  have hu : z.1=t • v+z.2 • p := eq_add_of_sub_eq ht
  rw [hu,show wedge v (hom f (t • v+z.2 • p) z.2)=
    ang f v*t^2+rotation f p v*t*z.2+wedge v (vel f p)*z.2^2 by
      simp [ang,rotation,vel,hom,jac,act,wedge];ring]
  apply pos_of_mul_pos_right (a:=4*ang f v) _ (by linarith only [h.1])
  have hh := mul_pos h.2 (sq_pos_of_pos hz)
  unfold measureCut at hh
  linarith only [hh,sq_nonneg (2*ang f v*t+rotation f p v*z.2)]
end Cut
end Chambers.Fence.Crowd
