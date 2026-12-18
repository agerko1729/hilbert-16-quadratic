import CleanMove261
import TestRaw261
open Set
noncomputable section
namespace Chambers.Tests
open FourCycles
open Chambers.Offset (Raw)
variable {p : Raw} {m : Plane}

theorem opposite_strict {v : Params} (hp : v.oneDirection) (he : v.field.eval m=0) (hy : 0<m.2) :
    Clean v.field m := by
  intro G hs P x hP
  have hr := v.saddleRange_of_cases (.inr hp)
  have hG := (sides hr he hy hP.1 hs).1
  rcases hp.2.1 with hq|hq
  · exact (one_multiplier hp hq hG hP).2.ne
  obtain ⟨_,_,d,hd⟩ := Saddle.flights_of_return hr hG hP
  have hh : 1<deriv P x := by
    rw [hd,←Real.exp_zero,Real.exp_lt_exp,sub_pos]
    exact One.high_duration hp hq (d.paired hr)
  exact hh.ne'

theorem opposite_clean (hn : 0 < p.N) (hq : p.q < 0 ∨ 1 < p.q)
    (ha : p.B^2+4*(1-p.q)*p.C < 0) (he : vel p.make m=0) (hy : 0 < m.2) :
    Clean (field p.make) m := by
  obtain ⟨w⟩ := roots hn
  rw [←field_eval,spec] at he
  rw [spec]
  have hh : w.params.oneDirection := by
    refine ⟨div_pos w.hr w.hs,hq,?_,?_⟩
    · intro e
      change p.q = -(1/2) at e
      have h : 1+2*p.q ≠ 0 := w.P_ne
      apply h; linarith
    change 1+4*(1-p.q)*(p.C/p.B^2)<0
    have hB : p.B ≠ 0 := w.B_ne
    rw [show 1+4*(1-p.q)*(p.C/p.B^2) = (p.B^2+4*(1-p.q)*p.C)/p.B^2 by field_simp]
    exact div_neg_of_neg_of_pos ha (sq_pos_of_ne_zero hB)
  have hs : ContDiff ℝ 3 w.change.map := by
    change ContDiff ℝ 3 (fun z : Plane => w.matrix.apply z+0)
    unfold Perko.Mat.apply;fun_prop
  exact Clean.pull w.change hs (opposite_strict hh (w.change.equilibrium he) (Roots.mot w hy))

end Chambers.Tests
