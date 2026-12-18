import SkiesRidge261

/-! Restoring affine coordinates along the secant motion. -/
open Set Function
noncomputable section
namespace Chambers.Trine.Data
open Chambers.Affine Wheel Skies
variable (w : Data) (t X : ℝ)
def shade := w.skew (X-w.excess)
def squareR : Matrix2 := ((1,0),(0,w.amp t))
def pivotR : Plane := (w.A*w.v*t,t)
def homeR (x : Plane) := act (w.squareR t) x+w.pivotR t
def backR := change (w.squareR t) (w.pivotR t) (w.ridge t X).f
def replaceQ (x : Plane) := driftQ x-t*w.bridgeLine x

theorem shade_val : (w.shade X).excess=X := by unfold shade excess;rw [skew_phase];unfold skew;ring
theorem shade_self : w.shade w.excess=w := by simp [shade,w.skew_zero]
theorem homeR_id (x : Plane) : w.homeR t x=(x.1+w.A*w.v*t,w.amp t*x.2+t) := by
  ext <;> simp [homeR,act,squareR,pivotR]
theorem replace_home (x : Plane) : w.replaceQ t (w.homeR t x)=w.amp t*driftQ x := by
  rw [homeR_id];unfold replaceQ driftQ bridgeLine amp;ring
theorem bridge_home (x : Plane) : w.bridgeLine (w.homeR t x)=(w.ridge t X).bridgeLine x := by
  rw [homeR_id];unfold bridgeLine ridge weave further lesser amp;ring
theorem square_det : determinant (w.squareR t)=w.amp t := by simp [squareR,determinant,wedge]

namespace Roots
variable {w t X} (h : w.Roots)
include h

theorem shade_good (X : ℝ) : (w.shade X).Roots := h.turn _
theorem shadow_move (x : Plane) (X : ℝ) :
    vel (w.shade X).f x=(w.k*w.bridgeLine x*w.splitLine x+X*driftQ x,driftQ x) := by
  rw [(h.shade_good X).move,shade_val];rfl

theorem home_direct (ht : t∈Ico 0 (1/w.A)) : 0<determinant (w.squareR t) := by rw [square_det];exact h.boost ht
theorem home_push (ht : t∈Ico 0 (1/w.A)) (X : ℝ) : Pushes (w.squareR t) (w.pivotR t) (w.ridge t X).f (w.backR t X) :=
  change_spec _ _ _ (h.home_direct ht).ne'

theorem split_home (ht : t∈Ico 0 (1/w.A)) (X : ℝ) (x : Plane) :
    w.splitLine (w.homeR t x)=(w.ridge t X).splitLine x := by
  rw [homeR_id];unfold splitLine
  change x.1+w.A*w.v*t+w.B+w.C-w.B*w.C*(w.amp t*x.2+t)=
    x.1+w.upperRoot t+w.lowerRoot t-w.upperRoot t*w.lowerRoot t*x.2
  rw [add_assoc x.1 (w.upperRoot t),w.span_id,h.prod_id ht]
  unfold spanS spanP;ring

theorem home_p (ht : t∈Ico 0 (1/w.A)) (X : ℝ) : w.homeR t (w.ridge t X).p=w.p := by
  rw [homeR_id,pole,pole]
  simp only [ridge,weave,further,amp]
  ext <;> dsimp <;> field_simp [h.posA.ne',(h.start_amp ht.1).ne'] <;> ring

theorem home_r (ht : t∈Ico 0 (1/w.A)) (X : ℝ) : w.homeR t (w.ridge t X).r=w.r := by
  rw [homeR_id,mark,mark]
  have hs : 1-t*w.A≠0 := by rw [mul_comm t];exact (h.stop_amp ht.2).ne'
  simp only [ridge,weave,lesser,amp]
  ext <;> dsimp <;> field_simp [hs,h.v.ne',(h.stop_amp ht.2).ne'] <;> ring

theorem home_vel (ht : t∈Ico 0 (1/w.A)) (x : Plane) (X : ℝ) :
    vel (w.backR t X) x=(w.k*w.bridgeLine x*w.splitLine x+X*w.replaceQ t x,w.replaceQ t x) := by
  have hf := h.home_push ht X
  obtain ⟨v,rfl⟩ := surj_frame hf x
  rw [hf.forward,(h.ridge_good ht).move,ridge_excess]
  change _=(w.k*w.bridgeLine (w.homeR t v)*w.splitLine (w.homeR t v)+X*w.replaceQ t (w.homeR t v),w.replaceQ t (w.homeR t v))
  rw [w.bridge_home t X,h.split_home ht X,w.replace_home]
  ext <;> simp [act,squareR,show (w.ridge t X).k=w.k from rfl]
  ring

theorem home_wedge (ht : t∈Ico 0 (1/w.A)) (x : Plane) (X : ℝ) :
    wedge (vel (w.shade X).f x) (vel (w.backR t X) x)= -t*w.k*(w.bridgeLine x)^2*w.splitLine x := by
  rw [h.shadow_move,h.home_vel ht];unfold replaceQ wedge;ring

theorem underB (ht : t∈Ioo 0 (1/w.A)) : w.amp t*(1/w.upperRoot t)+t < 1/w.B := by
  have ha := (div_lt_iff₀ (h.moveB ht.2)).mp (h.split_order ht).2.1
  have hp : 0<w.upperRoot t := (h.root_gap ht).1.trans (h.split_order ht).2.1
  rw [mul_one_div,←lt_sub_iff_add_lt,div_lt_iff₀ hp]
  apply lt_of_mul_lt_mul_left _ h.posB.le
  rw [show w.B*((1/w.B-t)*w.upperRoot t)=w.upperRoot t*(1-w.B*t) by field_simp [h.posB.ne']]
  exact ha

end Roots
end Chambers.Trine.Data