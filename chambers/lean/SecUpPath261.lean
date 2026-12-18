import SecUpTilt261
import SecUpLate261

/-! Leaving the rising resonance. A fixed small
detuning restores both strict algebraic gaps on the
compact path up to positive initial saddle trace. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecPair.Up
open Chambers.Affine Wheel
variable {f g : Coeff}

def test (f : Coeff) (z : ℝ × ℝ) :=
  z.2*(Angle.view f).rate-(tr f 0-2*z.2)*(lift f z).slope

namespace Root
variable (h : Root f)
include h

theorem test_cont : Continuous (test f) := by
  have he : Continuous (fun z => (lift f z).slope) := Slice.pace_cont.comp h.cont_lift
  unfold test;fun_prop

theorem search (hf : Holds f) : ∃ t r : ℝ,0<t ∧ 2*t<tr f 0 ∧ 0<r ∧ 0<test f (r,t) ∧
    ∀ u∈Icc 0 t,Holds (lift f (r,u)).f := by
  let v:=tr f 0/2
  have hv : 0<v := by unfold v;linarith only [h.mark]
  have hh : 0<test f (0,v) := by
    have he : tr f 0-2*v=0 := by unfold v;ring
    simp only [test,he,zero_mul,sub_zero]
    exact mul_pos hv (h.toResonant.slice h.regular).hz
  have h₁ : ∀ᶠ t in 𝓝[<] v,t∈Ioo 0 v ∧ 0<test f (0,t) := by
    have hu : Tendsto (fun t : ℝ => ((0:ℝ),t)) (𝓝[<] v) (𝓝 (0,v)) :=
      (tendsto_const_nhds.prodMk_nhds tendsto_id).mono_left nhdsWithin_le_nhds
    filter_upwards [Ioo_mem_nhdsLT hv,hu.eventually (h.test_cont.continuousAt.eventually_const_lt hh)] with t ht hu
    exact ⟨ht,hu⟩
  obtain ⟨t,ht,ht'⟩ := h₁.exists
  have hm : 2*t<tr f 0 := by unfold v at ht;linarith only [ht.2]
  have h₂ : ∀ᶠ r in 𝓝 (0:ℝ), 0<test f (r,t) :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (h.test_cont.continuousAt.eventually_const_lt ht')
  obtain ⟨r,hr,hp,hf⟩ := ((eventually_mem_nhdsWithin (s:=Ioi (0:ℝ))).and
    ((h₂.and (h.uniform hf hm)).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨t,r,ht.1,hm,hr,hp,hf⟩

theorem last {r t : ℝ} (hr : 0<r) (ht : 0<t) (hm : 2*t<tr f 0) (hp : 0<test f (r,t)) :
    0<(lift f (r,t)).model.d := by
  let w:=lift f (r,t)
  have hw : w.Valid := h.valid_lift hr ht.le hm.le
  have he : tr w.f (peg 1)=t := h.saddle ..
  have hi : tr w.f 0=tr f 0-2*t := mark ..
  have hu : w.rate=(Angle.view f).rate := start_rate ..
  change 0<w.model.d
  rw [hw.start,he]
  apply mul_pos hw.frame.1
  rw [Slice.duration,hi,div_mul_eq_mul_div,sub_pos,div_lt_iff₀ hw.hz,hu]
  exact sub_pos.mp hp

theorem promote (hf : Holds f) (hc : (Angle.view f).model.Carry g) : Face.reaches g := by
  obtain ⟨t,r,ht,hm,hr,hp,hh⟩ := h.search hf
  let z := fun u => lift f (r,u)
  let P := fun u => (z u).model
  have hi (u : ℝ) (hu : u∈Icc 0 t) : (z u).Valid :=
    h.valid_lift hr hu.1 (by linarith only [hm,hu.2])
  have hv : Continuous z := h.cont_lift.comp (continuous_const.prodMk continuous_id)
  have hw : ContinuousOn P (Icc 0 t) := fun u hu => ((hi _ hu).cont.comp hv.continuousAt).continuousWithinAt
  have ha : ∀ u∈Icc 0 t,(P u).Ready := by
    intro u hu
    have hs : axis f*u≤env f u+r*u := (h.high u).trans (le_add_of_nonneg_right (mul_nonneg hr.le hu.1))
    have he : tr (z u).f 0=tr f 0-2*u := mark ..
    have hpeg : tr (z u).f (peg 1)=u := h.saddle ..
    exact (hi _ hu).late (h.sharpAt ..) (by rw [he];linarith only [hm,hu.2])
      (h.forward hs hu.1) (hpeg.symm ▸ hu.1) (hh u hu)
  have he : (P 0).Carry g := by unfold P z;rw [h.at_start];exact hc
  have hh := (Base.carry_line isPreconnected_Icc hw ha (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le)).mp he
  exact hh.positive (h.last hr ht hm hp)

end Root
end Chambers.SecPair.Up
