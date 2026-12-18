import TrioFrame261
import TrioRise261
import TwinWalk261
import Reflect261

/-! In the aligned family the two sides reduce to representatives
related by reflection. -/
open Set
noncomputable section
namespace Chambers.Trio
open Chambers.Affine Chart Wheel
open Twin (mix mix0 mix1 blend)

def standard (s : ℝ) : Data := ⟨1/2,1,0,2,s⟩
def base (s : ℝ) := (standard s).F (standard s).high
namespace Data
variable (z : Data)

theorem horizontalize (h : z.Good) :
    ∃ w : Data, w.Good ∧ w.b = 0 ∧ JoinedIn U (z.F z.high) (w.F w.high) := by
  let w := fun t : ℝ => { z with b := t*z.b }
  let F := fun t => (w t).F (w t).high
  have he (t : ℝ) (ht : t ∈ Icc 0 1) : (w t).Good := by
    refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
    change (t*z.b)^2 < _
    rw [mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith only [ht.1,ht.2])).trans_lt h.2.2.2.2
  have hc : Continuous F := by
    apply continuous_pi; intro i; fin_cases i <;> simp [F,Data.F,high,Chart.rect,w] <;> fun_prop
  have hj := Twin.interval hc zero_le_one (fun t ht => (w t).nodal (he t ht) le_rfl)
  refine ⟨w 0,he 0 (by simp),by simp [w],?_⟩
  have he' : w 1 = z := by simp [w]
  simpa only [F,he'] using hj.symm

theorem basic (h : z.Good) (hb : z.b = 0) (s : ℝ) (hs : 0 < s*z.s) :
    JoinedIn U (z.F z.high) (Trio.base s) := by
  let w := fun t : ℝ => (⟨mix z.k (1/2) t,mix z.a 1 t,0,mix z.c 2 t,mix z.s s t⟩ : Data)
  let F := fun t => (w t).F (w t).high
  have he (t : ℝ) (ht : t ∈ Icc 0 1) : (w t).Good := by
    have hk := Twin.fraction ⟨h.1,z.low h⟩ ht
    have ha := blend h.2.1 zero_lt_one ht
    have hc : (w t).a < (w t).c := by
      have hv := blend (sub_pos.mpr h.2.2.1) zero_lt_one ht
      unfold mix at hv
      unfold w mix; linarith only [hv]
    refine ⟨hk.1,ha,hc,?_,?_⟩
    · have hu := blend hs (mul_self_pos.mpr (left_ne_zero_of_mul hs.ne')) ht
      apply right_ne_zero_of_mul (a:=s)
      unfold w mix; unfold mix at hu; linarith only [hu]
    change (0:ℝ)^2 < 4*(1-(w t).k)*(w t).c
    rw [zero_pow (by norm_num)]
    exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr hk.2)) (ha.trans hc)
  have hc : ContinuousOn F (Icc 0 1) := by
    intro t ht
    have hn : mix z.s s t ≠ 0 := (he _ ht).2.2.2.1
    have hmix (x y : ℝ) : ContinuousAt (mix x y) t := by unfold mix; fun_prop
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro i; fin_cases i <;> simp [F,Data.F,high,Chart.rect,w] <;> fun_prop (disch := positivity)
  have h₀ : w 0 = z := by cases z; simp_all [w,mix0]
  have h₁ : w 1 = standard s := by simp [w,standard,mix1]
  refine JoinedIn.ofLine hc (by simp [F,h₀]) (by simp [F,h₁,Trio.base]) ?_
  rintro _ ⟨t,ht,rfl⟩
  exact (w t).nodal (he _ ht) le_rfl

end Data

theorem sides {f : U} (h : NoOrbit f) (hr : profile f = (1,1,2,1)) :
    JoinedIn U f.val (base 1) ∨ JoinedIn U f.val (base (-1)) := by
  obtain ⟨z,d,hz,hd,hj⟩ := reach_data h hr
  have ht := z.ascend hz hd hj.target_mem ((noOrbit_eq (mk_eq_of_joined hj.joined_subtype)).mp h)
  obtain ⟨w,hw,hb,hh⟩ := z.horizontalize hz
  have he := (hj.trans ht).trans hh
  rcases lt_or_gt_of_ne hw.2.2.2.1 with h|h
  · exact .inr (he.trans (w.basic hw hb (-1) (by simpa using h)))
  exact .inl (he.trans (w.basic hw hb 1 (by simpa using h)))

theorem reflects : reflect (base 1) = base (-1) := by
  funext i; fin_cases i <;> norm_num [reflect,base,standard,Data.F,Chart.rect,Data.high]

theorem symmetric_bridge {f : U} (h : NoOrbit f) (hr : profile f = (1,1,2,1)) (hs : reflect f = f.val) :
    JoinedIn U (base 1) (base (-1)) := by
  have ht {g : Coeff} (he : JoinedIn U f.val g) : JoinedIn U f.val (reflect g) := by
    rw [←hs]
    exact (he.map reflect_cont.continuousOn).mono
      (by rintro _ ⟨x,hx,rfl⟩; exact (reflect_U _).mpr hx)
  rcases sides h hr with h|h
  · simpa only [reflects] using h.symm.trans (ht h)
  have he := ht h
  rw [←reflects,reflect_twice] at he
  exact he.symm.trans h

end Chambers.Trio
