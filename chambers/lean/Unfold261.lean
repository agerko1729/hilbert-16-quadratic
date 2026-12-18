import FocusHarmonic261
import FocusSeptic261
import FocusAccess261

/-! Arbitrary quadratic fields at a weak focus of orders two and
three. No transversality or local unfolding assumptions are needed.
The alternating signs are attained at fixed marked linearization,
followed by trace detuning. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace FourCycles.Focus.General

def factor (C : Quad) := if C.p+C.r = 0 then (C.q+2*C.w)/(C.u+C.w)
  else (C.v+2*C.p)/(C.p+C.r)

def project (C : Quad) (h : ℝ) := slice (C.p-C.r-C.v) (C.u-C.w+C.q) (C.p+C.r) (C.u+C.w) h

def twist (C : Quad) := phase (C.p-C.r-C.v) (C.u-C.w+C.q) (C.p+C.r) (C.u+C.w)

def gain (C : Quad) := multiplier (C.p-C.r-C.v) (C.u-C.w+C.q) (C.p+C.r) (C.u+C.w) (factor C)

variable {C : Quad}

theorem project_eq (h : D4 C = 0) (hn : C.p+C.r ≠ 0 ∨ C.u+C.w ≠ 0) :
    C = project C (factor C) := by
  obtain ⟨r,hr⟩ := on_slice h hn
  have ha : C.q+2*C.w = r*(C.u+C.w) := by
    have he := congrArg (fun D : Quad => D.q+2*D.w) hr
    simpa [slice] using he
  have hb : C.v+2*C.p = r*(C.p+C.r) := by
    have he := congrArg (fun D : Quad => D.v+2*D.p) hr
    simpa [slice] using he
  have he : factor C = r := by
    unfold factor
    split
    · rename_i hx
      exact (div_eq_iff (hn.resolve_left (not_not.mpr hx))).2 ha
    · rename_i hx
      exact (div_eq_iff hx).2 hb
  rw [he]
  exact hr

theorem D6_D8 (h : D4 C = 0) :
    D6 C = factor C * (5-factor C) * twist C / 192 ∧
    D8 C = factor C * twist C * gain C / 36864 := by
  by_cases hn : C.p+C.r ≠ 0 ∨ C.u+C.w ≠ 0
  · have he := project_eq h hn
    exact ⟨(congrArg D6 he).trans (D6_slice _ _ _ _ _),
      (congrArg D8 he).trans (D8_slice _ _ _ _ _)⟩
  have hz : D6 C = 0 ∧ D8 C = 0 := by
    by_contra! hh
    apply hn
    by_cases h' : D6 C = 0
    · exact nonharmonic (.inr (hh h'))
    · exact nonharmonic (.inl h')
  push Not at hn
  simp [twist,phase,hn.1,hn.2,hz.1,hz.2]

theorem septic_location (h : D4 C = 0) (hq : D6 C = 0) (he : D8 C ≠ 0) :
    C = project C 5 ∧ twist C ≠ 0 := by
  have hh := project_eq h (nonharmonic (.inr he))
  obtain ⟨h₁,h₂⟩ := D6_D8 h
  have ha : factor C ≠ 0 := by
    intro hn; simp [h₂,hn] at he
  have hb : twist C ≠ 0 := by
    intro hn; simp [h₂,hn] at he
  have hh' : 5-factor C = 0 := by
    rw [h₁] at hq
    simpa [ha,hb] using hq
  rw [←sub_eq_zero.mp hh'] at hh
  exact ⟨hh,hb⟩

end FourCycles.Focus.General

namespace Chambers.Hopf
open FourCycles.Focus.General (mode D4 D6 D8 factor twist gain D6_D8 nonharmonic septic_location)
variable {f : Coeff} {p : Plane} {s : ℝ}

theorem higher_formula (h : first f p = 0) :
    let C := mode (field f) p
    second f p = factor C * (5-factor C)*twist C/192 ∧
    third f p = factor C * twist C * gain C/36864 :=
  D6_D8 (by simpa [first] using h)

theorem quintic (hz : vel f p = 0) (ht : tr f p = 0) (hd : 0 < det f p)
    (hf : first f p = 0) (hq : 0 < second f p*s) : Steps s 2 (f,p) :=
  quintic_steps_of_mode hz ht hd hf hq rfl (nonharmonic (.inl (left_ne_zero_of_mul hq.ne')))

theorem septic (hz : vel f p = 0) (ht : tr f p = 0) (hd : 0 < det f p)
    (hf : first f p = 0) (hq : second f p = 0) (he : third f p*s < 0) : Steps s 3 (f,p) := by
  have hh : D4 (mode (field f) p) = 0 := by simpa [first] using hf
  obtain ⟨hm,hc⟩ := septic_location hh hq (left_ne_zero_of_mul he.ne)
  exact steps_three hz ht hd hf hq he (quintic_access hz ht hd (right_ne_zero_of_mul he.ne) hm hc)

open Chambers.Affine

theorem Clean.two_row (hc : Clean f p) (ha : 0 < (jac f p).2.1) (hs : sigma f = s)
    (h₁ : first f p = 0) (h₂ : 0 < second f p) :
    ∃ y : sourceFields s equalCounts, Hopf.row y = (lifted f,2,2) :=
  hc.higher_row (n:=1) (quintic hc.zero hc.trace hc.positive h₁ (by rwa [mul_one])) ha hs

theorem Clean.three_row (hc : Clean f p) (ha : 0 < (jac f p).2.1) (hs : sigma f = s)
    (h₁ : first f p = 0) (h₂ : second f p = 0) (h₃ : third f p < 0) :
    ∃ y : sourceFields s equalCounts, Hopf.row y = (lifted f,3,3) :=
  hc.higher_row (n:=2) (septic hc.zero hc.trace hc.positive h₁ h₂ (by rwa [mul_one])) ha hs

end Chambers.Hopf
