import SingleBoat261
import SingleTest261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Flank.Hub
open Well
variable {j x y g a : ℝ} {v : Well}
def z (j x y a : ℝ) := (a+j-1)/(x+y+j-2)
def make (g j x y a : ℝ) : Well := ⟨1/j,a,x*z j x y a,y*z j x y a,g⟩
def fee (j : ℝ) := (j-2)^2/(4*(1+j))
def floorH (j x y : ℝ) := max 1 (fee j/(x*y))
structure Cup (g j x y : ℝ) : Prop where
  unit : |g|=1
  pos : 0<j
  polar : (j-2)*g<0
  l : 0<x
  r : x<y
  mid : x<1
  span : 0<x+y+j-2
structure Fill (g j x y a : ℝ) : Prop extends Cup g j x y where
  tall : floorH j x y<a
namespace Fill
variable (h : Fill g j x y a)
include h
theorem ht : 1<a := (le_max_left _ _).trans_lt h.tall
theorem z₀ : 0<z j x y a := div_pos (by linarith only [h.ht,h.pos]) h.span
theorem wide : (make g j x y a).Wide :=
  ⟨one_div_pos.mpr h.pos,h.unit,h.ht,mul_pos h.l h.z₀,mul_lt_mul_of_pos_right h.r h.z₀⟩
theorem Aeq : (make g j x y a).A=(j-2)*g/j := by unfold A make;dsimp;field_simp [h.pos.ne']
theorem Aneg : (make g j x y a).A<0 := by rw [h.Aeq];exact div_neg_of_neg_of_pos h.polar h.pos
theorem scalar : (make g j x y a).seed=(make g j x y a).A*z j x y a := by
  have hz : z j x y a*(x+y+j-2)=a+j-1 := div_mul_cancel₀ _ h.span.ne'
  unfold seed T A make;dsimp
  field_simp [h.pos.ne']
  linear_combination -g*hz

theorem gap : (make g j x y a).seed^2<(make g j x y a).width := by
  have hn := (div_lt_iff₀ (mul_pos h.l (h.l.trans h.r))).mp ((le_max_right _ _).trans_lt h.tall)
  have hu := (div_lt_iff₀ (mul_pos (by norm_num : (0:ℝ)<4) (add_pos zero_lt_one h.pos))).mp hn
  rw [h.scalar,h.Aeq]
  apply sub_pos.mp
  have he : (make g j x y a).width-((j-2)*g/j*z j x y a)^2=
      (4*(1+j)*a*x*y-(j-2)^2)*(z j x y a/j)^2 := by
    rcases (unit_iff _).mp h.unit with hg|hg <;> unfold width make <;> dsimp <;> rw [hg] <;>field_simp [h.pos.ne'] <;> ring
  rw [he]
  exact mul_pos (by linarith only [hu]) (sq_pos_of_pos (div_pos h.z₀ h.pos))
theorem neg : (make g j x y a).seed<0 := by rw [h.scalar];exact mul_neg_of_neg_of_pos h.Aneg h.z₀
theorem enter : (make g j x y a).Inlet := by
  refine ⟨h.wide,h.gap,?_,h.wide.dark_score h.gap h.Aneg h.neg⟩
  unfold barrier
  rw [h.scalar]
  exact sub_pos.mpr (mul_lt_mul_of_neg_left (mul_lt_of_lt_one_left h.z₀ h.mid) h.Aneg)
theorem stream (hc : y<1 ∨ 4*(make g j x y a).indexN≤(make g j x y a).traceSeed (-(make g j x y a).b)^2) :
    (make g j x y a).Stream := by
  apply h.enter.fails ((mul_neg_of_neg_of_pos h.Aneg (zero_lt_one.trans h.ht)).trans (neg_pos.mpr h.neg))
  rcases hc with hc|hc
  · left;rw [h.scalar]
    exact mul_lt_mul_of_neg_left (mul_lt_of_lt_one_left h.z₀ hc) h.Aneg
  exact .inr hc
end Fill
end Chambers.Flank.Hub