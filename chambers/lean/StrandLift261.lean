import StrandMarch261

/-! A finite affine arc is traversed
    by the projected spherical flow. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Strand.March
open Chambers.Lift
variable {f:Coeff} {z:ℝ→Plane} {l r:ℝ}
theorem traverses (hr:l<r) (hz:∀ t∈Icc l r,HasDerivAt z (vel f (z t)) t):
    ∃ s>0,go f (z l) s=z r:=by
  let clamp(t:ℝ):=max l (min r t)
  have hm (t):clamp t∈Icc l r:=⟨le_max_left ..,max_le hr.le (min_le_left ..)⟩
  have he(t) (ht:t∈Icc l r):clamp t=t:=by simp [clamp,min_eq_right ht.2,max_eq_right ht.1]
  let W(t:ℝ):=speed (z (clamp t))
  have hw:Speed W:=by
    have hc:Continuous clamp:=by unfold clamp;fun_prop
    refine ⟨continuous_iff_continuousAt.mpr (fun t=>continuous_speed.continuousAt.comp
      ((hz _ (hm t)).continuousAt.comp hc.continuousAt)),1,one_pos,?_⟩
    intro t
    have hd: (up (z (clamp t))).2≤1:=by
      have hd:=(up_disk (z (clamp t))).1
      nlinarith only [hd,sq_nonneg (up (z (clamp t))).1.1,sq_nonneg (up (z (clamp t))).1.2]
    rwa [height,inv_le_one₀ (speed_pos _)] at hd
  let u:=hw.iso
  let A(t:ℝ):=up (z (u.symm t))
  have hA (t:ℝ) (ht:t∈Icc (u l) (u r)):HasDerivAt A (compact f (A t)) t:=by
    have ht':u.symm t∈Icc l r:=⟨u.le_symm_apply.mpr ht.1,u.symm_apply_le.mpr ht.2⟩
    have hh:=(up_rate (hz _ ht')).scomp t (hw.backwards t)
    rw [show W (u.symm t)=speed (z (u.symm t)) by simp only [W,he _ ht'],
      smul_smul,inv_mul_cancel₀ (speed_pos _).ne',one_smul] at hh
    exact hh
  let B(t:ℝ):=drive f (z l) (t-u l)
  have hb(t:ℝ):HasDerivAt B (compact f (B t)) t:=by
    have hd:=((solution f (z l)).ode (t-u l)).scomp (h:=fun t:ℝ=>t-u l) t ((hasDerivAt_id' t).sub_const (u l))
    rw [one_smul] at hd;exact hd
  have hf:ContDiff ℝ 1 (compact f):=by unfold compact radial hom;fun_prop
  obtain ⟨K,hK⟩:=LocallyLipschitzOn.exists_lipschitzOnWith_of_compact disk_compact hf.locallyLipschitz.locallyLipschitzOn
  have h:EqOn A B (Icc (u l) (u r)):=ODE_solution_unique_of_mem_Icc_right
    (v:=fun _=>compact f) (s:=fun _=>disk) (fun _ _=>hK)
    (fun _ ht=>(hA _ ht).continuousAt.continuousWithinAt)
    (fun _ ht=>(hA _ ⟨ht.1,ht.2.le⟩).hasDerivWithinAt) (fun _ _=>up_disk _)
    (fun _ _=>(hb _).continuousAt.continuousWithinAt) (fun _ _=>(hb _).hasDerivWithinAt)
    (fun _ _=>(solution ..).mem _) (by simp [A,B])
  have hs:=u.strictMono hr
  refine ⟨u r-u l,sub_pos.mpr hs,?_⟩
  simpa only [go,A,B,OrderIso.symm_apply_apply,affine_up] using congrArg affine (h (right_mem_Icc.mpr hs.le)).symm
end Chambers.Strand.March