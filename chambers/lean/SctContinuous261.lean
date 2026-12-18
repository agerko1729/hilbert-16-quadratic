import SctResLift261

/-! The return parameter and the normalized secant
    coefficients vary continuously on the resonant section. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.View
open Chambers.Affine
variable {r : View}

theorem Valid.cont_back (h : r.Valid) : ContinuousAt back r := by
  have hv : ContinuousAt speed r := by
    have hu : Continuous (fun r : View => tr r.f 0) := by unfold f tr;fun_prop
    have hc : Continuous (fun r : View => r.f 7) := by unfold f;fun_prop
    exact hu.continuousAt.div hc.continuousAt h.mark.ne'
  have hc : ContinuousAt (fun r : View => (r.f,shear (-r.speed))) r := by unfold f shear;fun_prop
  have hh : Continuous (fun v : Coeff×Matrix2 => leftPair v.1 v.2) :=
    SaddleForm.left_cont continuous_fst continuous_snd
  change ContinuousAt ((fun v : Coeff×Matrix2 => leftPair v.1 v.2) ∘ (fun r : View => (r.f,shear (-r.speed)))) r
  exact hh.continuousAt.comp hc

theorem Valid.cont (h : r.Valid) : ContinuousAt out r := by
  have hv : Continuous (fun f : Coeff => Real.sqrt (det f 0)) := by unfold det;fun_prop
  have hc : ContinuousAt c r := (hv.continuousAt.comp h.cont_back).inv₀ (Real.sqrt_pos.mpr h.sole_back.2.1).ne'
  have hv : Continuous (fun v : Coeff×Plane => ((v.2,act (jac v.1 0) v.2):Matrix2)) := by unfold act jac;fun_prop
  have hj : ContinuousAt J r := hv.continuousAt.comp ((hc.smul h.cont_back).prodMk continuousAt_snd)
  have he : Continuous (fun M : Matrix2 => determinant M) := by unfold determinant wedge;fun_prop
  have hu : Continuous (fun M : Matrix2 => adj M) := by unfold adj;fun_prop
  have hi : ContinuousAt (fun v : View => inv v.J) r :=
    ((he.continuousAt.comp hj).inv₀ h.frame.2.1.ne').smul (hu.continuousAt.comp hj)
  have hw : ContinuousAt W r :=
    change_contAt hi continuousAt_const (hc.smul h.cont_back) (det_inv_pos h.frame.2.1).ne'
  have hz : ContinuousAt z r := by unfold z gain f u;fun_prop
  have hh (i : Fin 12) : ContinuousAt (fun v : View => v.W i) r := (continuous_apply i).continuousAt.comp hw
  exact (((continuousAt_const.sub (hh 4)).prodMk (hh 11).neg).prodMk
    (((hh 5).add (hh 10)).prodMk (hh 10))).prodMk hz

end Chambers.Sct.View
namespace Chambers.Sct.Base
open Wheel Chambers.Affine
variable {P : Base} {t : ℝ}

theorem Resonant.cont (h : P.Resonant) : ContinuousAt fromR P := by
  have hv : Continuous V := by
    apply continuous_pi;intro i
    fin_cases i <;> simp [V,rate,w,k,a,b,d,z] <;>fun_prop
  exact h.viewed.cont.comp (hv.prodMk continuous_const).continuousAt

theorem Valid.high_trace (v : P.Valid) (ht : t∈Ioo 0 (P.stop 0))
    (hf : P.F 0 t∈U) (hc : (sizes (P.F 0 t) 0).2=2) : 0<tr (P.F 0 t) (peg 1) := by
  have hm := (Capture.upper _ hf).mark hf (P.origin 0 t)
  have hh := (cont_trial t).tendsto (P,0)
  have he : ∀ᶠ p : Base×ℝ in 𝓝 (P,0), p.1.Valid → 0<p.2 → 0<tr (p.1.F p.2 t) (peg 1) := by
    filter_upwards [v.aim,(cont_pair v).eventually_const_lt ht.2,hh.eventually (Duet.Hyper.near_join hf),
      (hh.prodMk_nhds tendsto_const_nhds).eventually hm] with p hp htop hj hsize hv he
    have w := hp hv he
    have hcount : (sizes (p.1.F p.2 t) 0).2=2 := (congrArg Prod.snd (hsize (p.1.origin _ _))).trans hc
    exact (Route.ok_of_count (L:=w.path) ⟨ht.1,htop⟩ hj.target_mem hcount).positive
  have h₀ : Tendsto (fun e : ℝ => (P,e)) (𝓝[>] 0) (𝓝 (P,0)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  obtain ⟨e,h,hk⟩ := (eventually_mem_nhdsWithin.and (h₀.eventually he)).exists
  have hv : 0<tr (P.F e t) (peg 1) := hk v h
  rw [flow] at hv ⊢
  linarith only [hv,mul_pos ht.1 (show 0<e from h)]

end Chambers.Sct.Base
