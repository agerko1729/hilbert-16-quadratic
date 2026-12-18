import AscendBasinCenter261
import AscendBasinNoArc261

/-! Three strict crossing tests exclude a separated
bounded carrier at an upper sink. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles Confinement One.Stable
open Chambers.Affine
open Bautin (model)
open Turn
variable {p : Params} {m : Plane} {L I J R : ℝ}

theorem area_eigen (he : p.field.eval m=0) :
    (field (central p m)).trace 0=p.field.trace m ∧ (field (central p m)).det 0=p.field.det m := by
  have hv := (translate he).eigenvalues m
  rw [act_id,add_neg_cancel] at hv
  simpa only [←field_trace,←field_det,model_field] using hv

theorem centered_focus (he : m∈p.field.good) : (0:Plane)∈(field (central p m)).good := by
  have hv := area_eigen he.1
  refine ⟨?_,by rw [hv.1,hv.2];exact he.2⟩
  simpa using (centered he.1 m).trans he.1

theorem rotor (he : m∈p.field.good) (hy : 0<m.2) : Wheel.Rotor (central p m) := by
  have hg := centered_focus he
  have hF : Node.Focus (jac (central p m) 0) := by
    rw [Node.Focus,trace_jac,determinant_jac,←field_trace,←field_det];exact hg.2
  refine ⟨(field_eval ..).symm.trans hg.1,fun u hu => pos_of_mul_pos_right (hF.sign hu) ?_⟩
  simpa [jac,Turn.central] using hy.le

theorem centered_finite (he : p.field.eval m=0) (hi : ¬badInfinity (model p))
    (hs : SimpleZeros (model p)) : ∀ᶠ d in 𝓝 (0:ℝ),(zeros (Wheel.bias (central p m) d)).Finite := by
  have hg := translate he
  have hl := leading_of_good_infinity (mt hg.inverse.infinity hi)
  have hd := Wheel.simple_push hg hs
  have hv : Tendsto (Wheel.bias (central p m)) (𝓝 0) (𝓝 (central p m)) := by
    simpa only [Wheel.bias_zero] using (Wheel.bias_cont (central p m)).tendsto (0:ℝ)
  filter_upwards [hv.eventually (Zeros.leading_persists hl),hv.eventually (Zeros.simple_persists hl hd)] with d h₁ h₂
  exact Zeros.finite h₁.1 h₂

theorem saturated (s : Stack p m) (hl : deriv (δ p m) s.l≠0) (hc : deriv (δ p m) s.c≠0)
    (hr : 0<deriv (δ p m) s.r) : Nonempty (Turn.Saturated (central p m)) := by
  have he := s.low.zero
  have hx {x : ℝ} (h : Cross p m x) :=
    carry_hit he (show x∈hits p.field m from ⟨h.ray,sub_eq_zero.mpr h.fix⟩)
  obtain ⟨h₁,h₁'⟩ := hx s.low
  obtain ⟨h₂,h₂'⟩ := hx s.mid
  obtain ⟨h₃,h₃'⟩ := hx s.high
  refine ⟨⟨s.l,s.c,s.r,s.lc,s.cr,h₁,h₂,h₃,h₁'.symm ▸ hl,h₂'.symm ▸ hc,h₃'.symm ▸ hr,
    ?_,centered_focus s.good,(area_eigen he).1.symm ▸ s.strong⟩⟩
  simp [field,Turn.central,Field.T,Field.quad,Poly.quad,Poly.eval]

theorem Waves.guard (w : Waves p m L I J R) (hm : SinkMode p) (hi : ¬badInfinity (model p))
    (hs : SimpleZeros (model p)) : Wheel.Safe (model p) m := by
  obtain ⟨s,_,_,_,_,_,hr⟩ := w.roots
  obtain ⟨t⟩ := saturated s (w.simple hm s.low) (w.simple hm s.mid) (lt_of_le_of_ne hr (w.simple hm s.high).symm)
  apply Wheel.Safe.pull (translate w.zero)
  rw [act_id,add_neg_cancel]
  intro K hK hS
  exact t.excludes (hK.guard (rotor s.good w.pos) ((good_det t.good).trans_eq (field_det ..))) hS
    (centered_finite w.zero hi hs)
end Chambers.Ascend.Basin
