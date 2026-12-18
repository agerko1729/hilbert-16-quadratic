import BendSweep261
import DuplexSteer261

/-! A strict trapping curve at a weak mark forces every nearby
    source with that mark and finitely many equilibria to carry
    a surrounding periodic orbit. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Flank
open Chambers.Affine Wheel
variable {f g : Coeff} {K : Set Plane} {M : Matrix2} {u p : Plane} {d : ℝ}
def Caller (f : Coeff) (p : Plane) :=
  ∀ᶠ g in 𝓝 f,vel g p=0 → 0<tr g p → 0<det g p → (zeros g).Finite → Tests.At g p

theorem Caller.frame (h : Pushes M u f g) (hc : Caller g (act M p+u)) : Caller f p := by
  have ht := change_cont (M:= fun _ : Coeff => M) (u:=fun _ : Coeff => u)
    continuous_const continuous_const continuous_id (fun _ => h.nonsingular)
  have hh : Tendsto (change M u) (𝓝 f) (𝓝 g) := by
    rw [←(change_spec M u f h.nonsingular).unique h]
    exact ht.tendsto _
  filter_upwards [hh.eventually hc] with k hk hz hs hd hf
  have hu := change_spec M u k h.nonsingular
  have hw := hk ((frame_zeros hu _).mpr hz) ((hu.eigenvalues p).1.symm ▸ hs)
    ((hu.eigenvalues p).2.symm ▸ hd) (finite_push hu hf)
  have hv := hw.push hu.inverse
  rwa [act_add,inv_act _ _ hu.nonsingular,add_neg_cancel_right] at hv

theorem Caller.smaller (h : Caller (d • f) p) (hd : 0<d) : Caller f p := by
  have ht : Continuous (fun g:Coeff => d • g) := by fun_prop
  filter_upwards [(ht.tendsto _).eventually h] with k hk hz hs hh hf
  have hw := hk (by rw [vel,smul_hom,←vel,hz,smul_zero])
    (by rw [smul_tr];exact mul_pos hd hs) (by rw [smul_det];exact mul_pos (sq_pos_of_pos hd) hh)
    (finite_scale hd.ne' hf)
  have hv := at_scale (inv_ne_zero hd.ne') hw
  rwa [inv_smul_smul₀ hd.ne'] at hv

theorem twice_initial (f : Coeff) (p : Plane) :
    spin f p+spin f (-p)=2*initial f p := by
  simp [spin,initial,vel,hom,jac,wedge,act];ring

theorem radial_call {L : Plane → ℝ} (h : Guard g K) (hr : RegularRim g K)
    (hc : ∀p,vel f p=vel g p-L p • p) (hl : ∀p∈closure (Wheel.inner K),0<L p) : Caller f 0 := by
  have hs (p : Plane) : spin f p=spin g p := by simp [spin,hc,wedge];ring
  have hz : vel f 0=0 := by rw [hc,h.toRotor.base,smul_zero,sub_zero]
  have hf : Rotor f := by
    refine ⟨hz,fun p hp => ?_⟩
    have hv := twice_initial f p
    rw [hs,hs,twice_initial] at hv
    linarith only [hv,h.toRotor.rot p hp]
  have he : Enters f g K := by
    intro p hp
    have hn : p≠0 := by intro e;subst p;exact hr _ hp h.toRotor.base
    rw [hc,show wedge (vel g p) (vel g p-L p • p)=L p*spin g p by simp [wedge,spin];ring]
    exact mul_pos (hl _ (Guard.rim_closure hp)) (hr.strict h (Guard.rim_closure hp) hn)
  have hp : RadialPull f K := by
    intro p hp hn t ht
    have hh := hr.strict h hp hn
    rw [←hs,spin,ht,wedge_scale₂,wedge_fixed,mul_zero] at hh
    exact (lt_irrefl _ hh).elim
  filter_upwards [he.near h,hp.near h hf,hf.near] with k hk hs hf hz ht hd hi
  obtain ⟨G,hG,_,hu⟩ := h.pull_orbit (hf hz) hk (hs hz) ht hd hi
  exact ⟨hz,hd,.inr ⟨G,hG,hu⟩⟩

theorem neg_frame (h : Pushes M u f g) : Pushes M u (-f) (-g) := by
  refine ⟨h.nonsingular, fun z => ?_⟩
  have hx (k : Coeff) (w : Space) : pairH (-k) w= -pairH k w := by
    rw [←neg_one_smul ℝ k,pairH,smul_hom,neg_one_smul];rfl
  rw [hx,hx,act_neg,h.action]

end Chambers.Flank