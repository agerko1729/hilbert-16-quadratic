import AscendBasinPhase261
import NodeTable261

/-! Reversing time restores the orientation of a marked source.
On the weak trace sheet this reverses the signs of the focal quantities. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles (Params)
open FourCycles.Focus.General (R K mode Quad slice phase multiplier D4_slice D6_slice D8_slice)
open Focused (u v a b strength)
open Bautin (model)
open Chambers.Affine
variable (f : Coeff) (m : Plane)

def invert (M : Quad) : Quad := ⟨-M.p,M.q,-M.r,M.u,-M.v,M.w⟩
theorem flip_mode : mode (field (-f)) m=invert (mode (field f) m) := by
  have hy : (field (-f)).Y.dx m= -(field f).Y.dx m := by
    simp [FourCycles.Poly.dx,field];ring
  have hx : (field (-f)).X.dx m= -(field f).X.dx m := by
    simp [FourCycles.Poly.dx,field];ring
  have hR : R (field (-f)) m=R (field f) m := by
    simp [R,hx,hy,div_neg,neg_div]
  have hK : K (field (-f)) m= -K (field f) m := by
    simp only [K,FourCycles.Confinement.freq,field_det,Node.neg_det,hy,div_neg]
  unfold mode invert
  simp only [FourCycles.Focus.General.poly,FourCycles.Focus.General.wave,FourCycles.Focus.General.back,
    FourCycles.Focus.General.frame,hR,hK]
  simp [FourCycles.Focus.General.original,field,div_neg]
  repeat' constructor
  all_goals ring

theorem flip_slice (A B X Y h : ℝ) : invert (slice A B X Y h)=slice (-A) B (-X) Y h := by
  simp [FourCycles.Focus.General.slice,invert]
  repeat' constructor
  all_goals ring

theorem flip_jac : (jac (-f) m).1.2= -(jac f m).1.2 := by simp [jac];ring

theorem flipped_path {g : Coeff} (hg : JoinedIn U f g) : JoinedIn U (-f) (-g) :=
  (hg.map continuous_neg.continuousOn).mono (by rintro _ ⟨k,hk,rfl⟩;exact (neg_U k).mpr hk)

variable {p : Params}
theorem Mark.cleared (h : Mark p) (hz : Hopf.first (model p) (vertex p)=0)
    (hs : strength p=5) (he : SimpleZeros (model p)) (hc : ¬circuit (model p)) :
    (-(model p),vertex p)∈Bautin.Cleared := by
  have ho := h.oscillator.trans (h.sliced hz)
  rw [hs] at ho
  have hn : mode (field (-(model p))) (vertex p)=slice (-(a p)) (b p) (-(u p)) (v p) 5 := by
    rw [flip_mode,model_field,ho,flip_slice]
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,Node.neg_infinity h.toArea.infinity,?_⟩,?_⟩
  · simp only [Node.neg_vel,neg_eq_zero];rw [←field_eval,model_field];exact h.zero
  · simp only [negate_trace,neg_eq_zero];exact (trace ..).symm.trans h.weak
  · rw [Node.neg_det,←field_det,model_field];exact h.positive
  · rw [flip_jac];exact neg_neg_of_pos (ascending _ _ h.toArea.pos)
  · rw [Hopf.first,hn,D4_slice,mul_zero]
  · rw [Hopf.second,hn,D6_slice];ring
  · have hh := (h.third hz hs).2
    have key : Hopf.third (-(model p)) (vertex p)= -Hopf.third (model p) (vertex p) := by
      rw [Hopf.third,hn,Hopf.third,model_field,ho,D8_slice,D8_slice]
      unfold phase multiplier
      ring
    rw [key];exact neg_neg_of_pos hh
  · intro z hh
    rw [Node.neg_vel,neg_eq_zero] at hh
    rw [Node.neg_det];exact he z hh
  intro hh
  apply hc
  simpa using reverse_circuit hh

end Chambers.Ascend.Basin
